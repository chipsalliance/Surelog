# Translating a mixed-language design: -vhd2sv, -sv2vhd

`surelog -vhd2sv -o <dir> <sources>` writes the design in one language,
SystemVerilog. A source already in that language is copied byte for byte.
Each VHDL source is translated. `-sv2vhd` is the other direction: VHDL
sources are copied, SystemVerilog / Verilog ones translated into VHDL-2008
(see [-sv2vhd](#-sv2vhd-systemverilog-to-vhdl)).

## Output layout

- Each source gives one output, at its path relative to the sources' common
  directory, under `<dir>`. Only the extension changes (`.vhd` to `.sv`).
- A file that holds several design units gives one file with the same
  units, in the same order, except that in VHDL a module comes after the
  modules of its file that it instantiates (VHDL analyses an entity before
  the architecture that instantiates it).
- `<dir>/translated.f` lists the outputs in the order of the sources, with
  paths relative to `<dir>`. The one exception: files that hold only
  packages come first, because SystemVerilog compiles a package before its
  use and the command line need not follow that order. A file of
  `-sv2vhd` comes after the files of the modules it instantiates, as VHDL
  analyses an entity before its instances, and after a file whose functions
  declared outside any module (`$unit`) it calls. Two files that depend on
  each other in these ways are refused.
- A file is not written when one of its units cannot be translated, or when
  its source has errors. In both cases the error says why (UH0771, UH0772).
- Surelog's own outputs (`slpp_all/`) are under `<dir>` too, because `-o` is
  Surelog's output directory.

## How

The translator reads the folded (non-elaborated) UHDM model of each VHDL
unit, as `VhdlUhdmBuilder` builds it, and prints SystemVerilog from it
(`src/Translate/VhdlToSv.cpp`). It never reads the elaborated instance tree.
A generic therefore stays a parameter, and an instance keeps its generic
map. With the option on, the builder changes how it builds a definition, and
only then:

- A generic stays symbolic instead of being folded to its default, so
  `W - 1` is printed as `W - 1`, not as `7`.
- An instance in a definition (`ref_module`) carries its generic map as
  `param_assigns` (UHDM `ref_module.param_assigns`).

Names keep their source spelling. VHDL is case-insensitive, and the
translator reads a declaration's spelling from the file. A name that is a
SystemVerilog keyword is written as an escaped identifier (`\begin `). A
VHDL extended identifier `\Name\` is the escaped identifier `\\Name\ `,
whose name keeps the backslashes, so it stays apart from the basic `name`.
Extended identifiers are case-sensitive: `\foo\` and `\Foo\` are two
units.

## What maps to what

| VHDL | SystemVerilog |
|---|---|
| package (types, constants) | package |
| entity + architecture | module; generics are parameters, ports are ports |
| `use work.p.all` | `import p::*;` in the module header |
| `use work.p.t` | `import p::t;`, and `import p::l;` of each literal `l` of an enumeration `t` |
| `use work.p;` (the package name, none of its items) | no import; `p.t` is `p::t` |
| an expanded name `work.p.t` of a package the unit does not use | `p::t` |
| `std_logic`, `std_logic_vector`, `unsigned`, `signed` | `logic`, `logic [h:l]`, `logic signed [h:l]` |
| `boolean`, `bit` | `logic`; a generic of type `boolean` is a `bit` parameter |
| `integer` | `int` |
| `integer range a to b`, `natural range ...` | `logic [n-1:0]`, the fewest bits that hold the range, signed if it has negative values |
| enumeration | `typedef enum logic [n-1:0]` with the fewest bits, in position order |
| record | `typedef struct packed` |
| constrained array of vectors | packed array; an array of `integer` is an unpacked one |
| an input port's default | the input port's default |
| signal or variable initial value | its initializer; a std_logic or vector signal declared without one starts X in SystemVerilog, U in VHDL |
| concurrent assignment, selected and conditional assignment | `assign`, `always_comb` with `case`, `?:` |
| a process with the clocked template (`if rst ... elsif rising_edge(clk)`) | `always_ff @(posedge clk or posedge rst)` with `<=` |
| a combinational process | `always_comb` with `=` |
| a process of `wait` statements (a testbench's) | `always begin ... end`; `initial` when it ends with `wait;` |
| a process of a sensitivity list that reports or asserts | `always begin ... @(list); end`, the process LRM 11.3 defines |
| `wait for 10 ns`, `wait on a, b`, `wait` | `#(10ns)`, `@(a or b)`, `wait (1'b0)` |
| `wait until c` | `do @(signals of c); while (!(c));` (VHDL waits for an event first) |
| `wait until rising_edge(clk)` | `@(posedge clk)` of a `bit`; of a `std_logic`, a wait for a change from 0 to 1 |
| `while`, `loop`, `exit [when]`, `next [when]` | `while`, `forever`, `[if (...)] break;`, `continue;` |
| `report m [severity s]`, `assert c report m severity s` | `$display` / `$info` / `$warning` / `$error` / `$fatal(1, ...)`, under `if (!(c))` |
| `std.env.finish`, `std.env.stop` | `$finish`, `$stop` |
| a signal of a package | a variable of the package |
| `clk <= not clk after 5 ns;` (a clock generator) | `always begin clk <= #(5ns) (~clk); @(clk); end` |
| `s <= v0, v1 after t1, ...;` in a process that runs once | `s <= v0; s <= #(t1) v1; ...` |
| component or entity instance | instance, `#(...)` from the generic map, an open output left empty |
| a component instance under default binding | the generics it does not map take the defaults of the component declaration, not of the entity (as the elaboration gives them) |
| `numeric_std` `+ - *`, `resize`, `to_unsigned`, `to_signed`, `to_integer`, `shift_left/right` | the operation in a size cast to the VHDL result width |
| `'length 'high 'low 'left 'right` | `$size $high $low $left $right` |
| `maximum`, `minimum` of two integers | the constant, or `((a) > (b) ? (a) : (b))`, an `int` |
| `sv2vhd_pkg`, the package `-sv2vhd` writes, and its functions | nothing (no import); each call is the expression of its value, below |

## What is lost, and what is refused

The translation is meant to give the same values, cycle for cycle, for every
input that has no metavalue. Where SystemVerilog cannot say the same thing,
the construct is refused by name (UH0771, at its position) rather than
translated approximately. A defect of the translator met in a unit is a
refusal of that unit ("internal error of the translator"), not a crash.

- **Nine-valued logic.** `'0' '1' 'X' 'Z'` map to `0 1 x z`. A literal
  `'U' 'W' 'L' 'H' '-'` is refused. VHDL resolution has no SystemVerilog
  form. A signal written by two concurrent statements is refused when the
  two may write the same element. Continuous assignments and instance
  outputs that write disjoint, static parts of one signal (record members,
  constant indexes or slices) are kept. A process must be the only writer
  of its signals.
- **Equality.** On `std_logic` and `std_logic_vector`, `=` is the
  predefined equality of enumeration values, where `'X' = 'X'` is TRUE.
  It is translated as `===`. The `numeric_std` `=` on `unsigned` /
  `signed` returns FALSE (with a warning) when an operand has a metavalue.
  It is translated as `==`, which gives `x`, and `x` takes the else branch
  of an `if` just as FALSE does. A `numeric_std` comparison of an
  `unsigned` with a `signed` or an `integer` compares the values: the
  unsigned operand is extended by a zero bit and compared signed (plain
  SystemVerilog would compare both unsigned). A string literal compared
  with a `signed` operand is `signed` too (`$signed(3'b010)`).
- **Logical operations of a bit and a vector** (VHDL-2008) apply the bit to
  each element, so the bit is replicated to the vector's width.
- **Integers.** `integer` is `int`. An overflow is a run-time error in VHDL
  and wraps in SystemVerilog. A ranged integer becomes a vector of its
  range, so a value outside the range is an error in VHDL and wraps in
  SystemVerilog. An integer value or range beyond 32 bits is refused.
- **Initial values.** An object declared without an initial value starts
  at `T'left` in VHDL. For a vector or std_logic object that is `'U'`, and
  `x` in SystemVerilog. For an integer it is the left bound of its range,
  for BIT and BOOLEAN `'0'` and FALSE, for an enumeration its first
  literal, for a record each element's: the translation writes it as the
  object's initializer.
- **Processes.** A combinational process must list every signal it reads,
  and must not read a signal it writes. Otherwise VHDL's semantics differ
  from `always_comb`, and the process is refused. A process with a clocked
  template it does not recognize is refused.
- **Processes of wait statements** (testbenches, Surelog #5056). A signal
  assignment is nonblocking, so a signal read after it keeps its old value
  until the next wait, as in VHDL; a variable assignment is blocking, and
  the process's variables are module variables, which keep their values
  between runs. A module of such a design declares `timeunit 1fs;
  timeprecision 1fs;` (VHDL's resolution). An assertion is an `if` of its
  message, not a SystemVerilog assertion, whose checking depends on the
  tool. Refused: `wait for 0 ns` (a delta cycle: SystemVerilog's regions do
  not count them, and a concurrent assignment of VHDL settles one delta
  later than a continuous one), a wait with both a timeout and a condition
  or a sensitivity list, `exit` or `next` of a named loop, and a process of
  no wait and no sensitivity list.
- **Time 0 of a design whose processes see it.** VHDL runs every process
  once at time 0 with the initial values of the signals; the value a
  concurrent assignment computes is an event a delta later (LRM 14.7.5).
  So in a design with a process of wait statements or one that reports,
  each concurrent statement is its process of LRM 11.6, of a nonblocking
  assignment: `y <= f(a);` is `always begin y <= f(a); @(a); end`, one of
  no signal read an `initial`, and a combinational process runs once at
  time 0, then at each event of its list. The signals they drive keep
  their initial values until then (`logic [63:0] s = '0;` and
  `initial s <= 64'hfedcba9876543210;`).
- **Delays** (Surelog #5056). VHDL's default, inertial delay deletes a
  pending transaction that a new assignment supersedes, where
  SystemVerilog's `s <= #(t) v` keeps each; `transport` and `reject`
  differ again. A delay is translated only where no transaction can be
  deleted, so that the mechanism does not matter:
  - a concurrent assignment that drives its signal from the signal
    itself alone (`clk <= not clk after 5 ns`, `n <= n + 1 after 7 ns`):
    its driver has one pending transaction at most. It becomes the
    process of LRM 11.6, `always begin s <= #(t) f(s); @(s); end`, which
    runs at time 0 and at each event of the signal;
  - a waveform of a process that runs once (it ends with `wait;`, or it
    is a concurrent waveform that reads no signal, such as
    `rst <= '1', '0' after 20 ns`), the only assignment of its signal in
    that process and outside a loop: every element matures.
  A process runs once also when its last statement is `wait;` after
  other waits. VHDL updates the signals whose transactions mature at a
  time before any process resumes at that time, where a delayed
  SystemVerilog assignment updates in the NBA region, after the active
  one: in a design of delayed assignments, a `wait for` is followed by a
  wait for that region (`vhd2sv_tick`), so the values the process reads
  are those of VHDL.
  Refused by name: a postponed process (SystemVerilog has no region for
  one), and any other delay (one in a process that runs again, in
  a process of a sensitivity list, in a loop, or to a signal the process
  assigns again, and a concurrent delay of another signal's value), a
  waveform of a null transaction, and a zero delay of a concurrent
  assignment.
- **Time and real values** (Surelog #5056). A `time` is a `longint` of
  femtoseconds, the unit of every translation (`timeunit 1fs`), and it is
  signed, as VHDL's is. `12 ns` in an expression is `64'sd12000000`, and
  `now` is `longint'($time)`. Times add and subtract. They multiply or
  divide by an integer, and a time divided by a time is an integer. `rem`
  of times is `%`, with the sign of the left operand, and `mod` is
  `((a % b) + b) % b`, with the sign of the right one. A time
  times a real is computed in double and rounded to the femtosecond, a
  half away from 0: that is nvc's rounding and SystemVerilog's conversion.
  A `real` is a `real`, and a floating-point type is a `typedef real`.
  `real(i)` is `real'(i)` and `integer(r)` is `int'(r)`, both rounded to
  the nearest, a half away from 0. An object of no initial value starts at
  its type's left bound: `time'low`, `real'low`, 0 fs for `delay_length`,
  or the left bound of a real subtype's range. A record with a real
  element is an unpacked structure, and an array of such records is an
  unpacked array. A generic of type `time` is a `longint` parameter.
  A `wait for` or an `after` can be a static time: one of literals,
  constants, generics and integer literals (`#((PERIOD / 2))`). When it
  reads a generic, its value at every instance of the design must be more
  than 0.
  A report writes each value as VHDL's image of it, whatever conversion
  the model guessed:
  - an integer with `%0d`;
  - a time with `%0d fs` (its primary unit);
  - a real with `%.15g` (the image is implementation defined; this is
    nvc's);
  - an enumeration value as its literal, a basic identifier in lower
    case;
  - a boolean as `true` or `false`;
  - a `bit` or `std_logic` value quoted (`'1'`), which `to_string` does
    not quote;
  - a vector as its bits. `to_hstring` and `to_ostring` give its digits in
    upper case (`vhd2sv_upper`, a function the unit declares), padded on
    the left to a whole digit: with 0, or with the sign of a `signed`.
  A `std_logic` value has SystemVerilog's four: x and z are written `X`
  and `Z`. `'U'`, `'W'` and `'-'` have no SystemVerilog value and are x
  (`X`); `'L'` and `'H'` are 0 and 1. A digit with an x or z bit is `X`
  or `Z`, where VHDL writes `Z` only for four `Z` bits.
  Refused by name:
  - a delay that is not static: at 0 it would be a delta cycle;
  - a delay of a generic that an instance sets to 0;
  - an object of a subtype of `time` with no initial value: the model keeps
    no range of a subtype of `time`, so its left bound is not known;
  - `now` in a package, which has no time unit of its own.
- **Subprograms** (Surelog #5056). A function is a `function automatic`
  and a procedure a `function automatic void`, or a `task automatic` when
  it waits or drives a signal. Automatic, because VHDL elaborates the
  declarations of a subprogram at each call, and a recursive call is then
  a plain call. A subprogram declared in a process is a module item. SV
  has no overloading, so overloads of one name in one scope are numbered:
  `add__1`, `add__2`, in declaration order. A call takes its actuals in
  the order of the formals, named or positional, and the default of each
  one it omits. An `in` formal of a variable or a constant is an `input`;
  `out` and `inout` are `output` and `inout`. SV copies those in and out
  at the return, as VHDL does for a scalar.
  - A procedure with a signal formal that it drives or waits on is
    written inline at each call, as a block. A task cannot take a signal:
    in Verilator, a `ref` argument takes no nonblocking assignment. The
    block holds the procedure's variables and its other formals as
    automatic variables, `vhd2sv_<procedure>_<n>_<name>`. A signal formal
    becomes its actual, and a `return` becomes a `disable` of the block's
    body. A procedure whose `wait for` reads a formal is also inline, so
    that the delay is the static value of the actual.
  - A subprogram with an unconstrained formal (`x : bit_vector`) is
    written once for each set of actual types (`rev__1`, `rev__2`). The
    attributes of the formal (`'left`, `'range`, `'length`...) become the
    bounds of the actual's type. Its value, when it is unconstrained,
    takes the type of the object it returns, or the width of a
    `numeric_std` operation (`x + 1`).
  - A concurrent procedure call may wait: its process is the call,
    followed by a wait on its signal inputs.

  Refused by name:
  - a `return` outside a subprogram;
  - a file formal;
  - a recursive call of an inline procedure. The block is written out at
    translation time, but the recursion depth is known only at run time.
    The procedure cannot be a task instead, since a task takes no signal
    it can drive with a nonblocking assignment;
  - a call of a procedure of a library: IEEE, or STD other than
    `std.env.finish` and `stop`.

  Not yet (SystemVerilog has an equivalent; a later family):
  - an actual of an unconstrained formal that is not the name of an
    object of a constrained type, such as a slice `f(a(3 downto 0))`.
    UHDM can carry the slice's type (an `expr` has a `typespec`), but the
    VHDL model sets none, so the copy has no type to take;
  - a composite signal formal of an inline procedure whose actual is not
    a name (a slice or an element): a selection of the formal in the body
    would have to be mapped onto the actual's indices.
- **std.textio** (Surelog #5056). A `line` is a `string`, and `null` is
  the empty string. `l.all` is the string itself, and
  `new string'(v)` is `v`. A file of type `text` is the `int` descriptor of
  `$fopen`. A declaration with `open ... is "name"` opens it with
  `$fopen(name, "r" | "w" | "a")`. `file_open`, `file_close` and `flush`
  are `$fopen`, `$fclose` and `$fflush`. An open that fails (`$fopen`'s
  0) is a `$fatal`, as an open of no status is an error in VHDL (LRM
  5.5.2). `output` is the standard output,
  written with `$write`, and `input` is the standard input.
  - `write(l, v, justified, field, digits | unit)` appends the image of
    `v` to the line, as nvc writes it. An integer is in decimal. A `bit`,
    a `bit_vector`, a `std_logic` or a `std_logic_vector` is in bits: a
    `std_logic` has SystemVerilog's four values, written in upper case
    as in a report. A boolean is `true` or `false`. A real is `%e`, or
    `%.Nf` of `digits` N. A time is in its unit, `ns` by default, with the
    digits of a fraction (`1.5 ns`). A string, a character or an image is
    its characters. `field` pads the image with spaces, on the left or
    the right. `swrite` appends a string, and `hwrite` and `owrite`
    append the digits of a vector in upper case.
  - `writeline(f, l)` writes the line and a new line, and empties the
    line. `readline(f, l)` reads a line without its new line.
    `endfile(f)` reads no further than one character ahead.
  - `read(l, v[, good])` takes a value from the front of the line. An
    integer, a boolean, a real, a bit, a `std_logic` or a vector skips
    leading white space. A string takes exactly its length in
    characters. `sread(l, s, n)` takes the next word. Without `good`, a
    read that fails is an `$error`. The helpers of these calls
    (`vhd2sv_readline`, `vhd2sv_read_int`...) are functions of each unit
    that uses std.textio.
  - `std_logic_1164`'s `write`, `read`, `hwrite`... of `std_ulogic`
    values are translated as std.textio's. Their defaults (`justified =>
    right`, `field => 0`) come from the package's declaration.
  - A string is a SystemVerilog `string`: a record of a string element is
    an unpacked struct, as one of a real element is.
  - Named association of the textio procedures (`digits => 2`,
    `unit => ps`) is in the order of the procedures' formals (LRM 16.4):
    the model holds no declaration of them, so the VHDL front end orders
    the actuals itself.

  Not yet (SystemVerilog has an equivalent; a later family):
  - `read(l, c)` of a character;
  - `file_open` with a status, files of a type other than `string`, and
    `read` and `write` of a time or of a value of a user type;
  - a line with an initial value, and an index or an attribute of a line
    other than `'length`;
  - an assignment to a slice of a string (`s(1 to 3) := "abc"`):
    `substr()` is no target, and the slice would need its characters
    assigned one at a time.
- **Access types** (Surelog #5056), other than `line`. `type p is access
  t` becomes a class `p` with one member, `v`, which holds the value
  designated. An access value is a handle of the class, and `null` is the
  null handle.
  - `new t'(x)` is `p::make(x)`. `new t` is `p::make0()`, or
    `p::make(t'left)` where SystemVerilog's initial value is not `t'left`.
    The access type is the one the target has, or the one of the unit (or
    of a package before it) that designates `t`.
  - `a.all` is `p::chk(a).v`, and a selected name through an access value
    (`c.next_cell`, `h.all.value`) is an element of that value.
    `chk` is a `$fatal` of the null handle: dereferencing `null` is an
    error in VHDL (LRM 8.3).
  - `=` and `/=` compare the handles. `deallocate(a)` sets `a` to `null`;
    the object is freed when no handle to it is left.
  - A record with an access element is an unpacked struct, and an array of
    access values is an unpacked array.
  - The class comes after the type it designates. An incomplete type
    declaration (`type cell;`) is a `typedef class p;` forward declaration.
  - Refused by name: an access value where a value of another type is
    wanted, or the reverse (`r := p` for `r := p.all`). The analyzer should
    reject this VHDL.

  Not yet (SystemVerilog has an equivalent; a later family):
  - an access type of an unconstrained array (`access bit_vector`,
    `access string`), which would need a dynamic array and the bounds of
    each value;
  - an access type declared in a subprogram: a class cannot be declared in
    a function, so the class would have to move to the module.
- **Characters and scalar attributes** (Surelog #5056).
  - A `character` is a `byte unsigned`: its position in ISO 8859-1. A
    character literal is its position (`8'd97`). An array of characters
    is an unpacked array.
  - An element of a string is its byte counted from the string's left
    bound, `s[(i) - 1]`, as a value or as a target.
  - In a report, a character is itself, and `character'image(c)` is
    quoted (`'a'`).
  - Characters compare by position.
  - An enumeration with character literals (`type t is ('0', '1', X)`)
    becomes an enumeration whose literals are the escaped identifiers
    `\'0' `. Its image is the literal, quoted as VHDL writes it.
  - Values of an enumeration compare by position: SystemVerilog encodes
    them from 0 in the order of the literals.
  - `T'pos(x)`, `T'val(n)`, `T'succ(x)`, `T'pred(x)`, `T'leftof(x)` and
    `T'rightof(x)` work on integer types, enumerations, characters, `boolean`
    and `bit`:
    - `'pos` of an enumeration, a character or a boolean is a cast to
      `int`. Of a literal, or of a value the model folded, it is the
      position.
    - `'val` is a cast of the position to the type.
    - `'succ` and `'pred` are the position plus or minus 1. `'leftof` and
      `'rightof` are the same for an ascending type, and the reverse for
      a descending integer subtype.
    - Each value `'val`, `'succ`, `'pred`, `'leftof` and `'rightof` return
      is checked against the range of `T` by `vhd2sv_in_range`, a `$fatal`
      out of the range (LRM 16.2.2). The values of `integer` itself are
      not checked.
  - A real operation with a universal integer operand (`real(c'pos) *
    0.5`, `2.0 * t'pos(x)`) converts the integer with `real'()`.
    Verilator cannot convert an `int'()` cast in real arithmetic.
  - Refused by name: a process variable with the name of a type of the
    unit. SystemVerilog has one name space for a module's types and
    objects, while in VHDL the variable hides the type.
  - Not yet: range checks of assignments to a subtype (VHDL's error when
    a value leaves the subtype's range), which apply beyond characters.
- **Variables of a combinational process.** A VHDL variable keeps its value
  from one run of its process to the next; tools read an `always_comb` as
  logic, and the initializer of a variable declared in it runs once. So a
  variable that a run may read before writing it whole, and that the
  process writes, is refused. One the process never writes is set to its
  initial value at the start of each run; one written before it is read
  takes no initializer.
- **Slices of `signed`.** A slice of a `signed` vector is `signed`; a
  SystemVerilog part-select is unsigned, so the translation reads it
  through `$signed()` (`resize(t(3 downto 0), 8)` is
  `$signed(8'($signed(t[3:0])))`).
- **A translation read back.** The `sv2vhd_pkg.vhd` that `-sv2vhd`
  writes is recognized by its text, which must be exactly that of the
  package. It translates to nothing, and its `use` writes no import.
  Each call of its functions becomes the SystemVerilog expression of the
  same value, X and Z bits included. The arguments are size cast to their
  VHDL widths. Some examples:
  - `sv_eq(a, b)` is `x` when a bit of either is X or Z, as the function
    tests first, else `a == b`;
  - `sv_ceq` of two widths is `1'b0`, since VHDL arrays of two lengths
    are not equal;
  - `sv_shl(x, n)` of an X or Z count is zero, since `n < x'length` is
    FALSE;
  - `sv_2s` is a 2-state cast through `longint`.

  Refused by name: `sv_sel` of values of two widths, `sv_2s` of more than
  64 bits, `sv_bitsel` or `sv_in` of a value that is not a vector of the
  design, and `sv_rep` of a count that is not a constant of at least 1. A
  package named `sv2vhd_pkg` with any other text is translated like any
  package, so its subprograms are translated like any others
  (**Subprograms** above).
- **`case`.** A VHDL case covers every value of its selector. When there is
  no `others` over an enumeration or an integer, the last alternative is
  the SystemVerilog `default`.
- **Not translated yet (refused).**
  - generate statements;
  - calls of IEEE subprograms other than the `numeric_std` ones above,
    and the subprograms the **Subprograms** section refuses;
  - attributes with a parameter other than those of **Characters and
    scalar attributes** (`'value`, `'image` other than in a report:
    above, **Time and real values**);
  - physical types other than `time`, and files of a type other than
    `text`;
  - string objects other than generics;
  - mode views; `inout` ports;
  - signal assignments with `after` or waveforms other than those
    below (**Delays**);
  - declarations in nested blocks (the constants, variables and types of
    a VHDL-2019 sequential block, elaborated at each run of the block);
  - a for loop whose body writes a variable its range reads (VHDL
    evaluates the range once, SystemVerilog the condition at each
    iteration);
  - multi-dimensional vector types;
  - null slices (bounds against the vector's direction), of a
    `std_logic_vector` or a `bit_vector`;
  - the ordering (`<`, `>=`...) of arrays that are not vectors, which is
    lexicographic in VHDL;
  - a record of no element;
  - a positional aggregate of more or fewer elements than its type has;
  - null ranges (`unsigned(0 downto 1)`, `bit_vector(W - 1 downto 0)`
    with a default `W` of 0): SystemVerilog has no empty vector;
  - an object of an unconstrained array type, a `bit_vector` port of no
    range among them (it takes its length from the actual);
  - under `ieee.std_logic_arith` (or `std_logic_unsigned`,
    `std_logic_signed`), a comparison of a vector with an integer, unless
    the integer is a constant that fits: the package converts the integer
    to the vector's length (+ 1 for an unsigned one), truncating it;
  - a deferred constant whose package body is not in the design;
  - the packages of the `nvc` library, which give values of the simulator;
  - a component instance whose elaborated instances take different
    generic values from the component declaration;
  - a constant whose value reads a signal or a variable;
  - a package instance declared in an entity (its generic map may read
    the entity's generics), and its entity;
  - two entities of one name in two libraries (`-map`): SystemVerilog
    modules share one name space;
  - a concurrent assignment to an element of a signal index (`s(i) <= v`:
    in VHDL it drives the whole of `s`, the other elements keeping their value);
  - generics of a type, subprogram or package.

## Verification

`scripts/translate_check.py` checks a translation in these ways:

1. Surelog parses and elaborates the output.
2. Verilator `--lint-only` accepts it. Only errors count, and an error in a
   copied original is reported apart.
3. A yosys + uhdm2rtlil miter of the original and the translation is
   proven (`sat -prove-asserts`, 12 cycles from zero for a clocked design).
   The designs' own assertions are removed first (`chformal -remove`):
   they hold for some inputs only, and whether both fire alike is the
   cosimulation's to check.
   The miter ignores an X of the original (`-ignore_gold_x`), and the
   cosimulation skips metavalues. So for a translation with X or Z
   literals, a second miter (`formal_xz`) compares those bits too: both
   designs are written as RTLIL, their z constants made x (`sat` reads a
   z as 0), and the miter no longer ignores X.
   A flip-flop that an asynchronous reset does not reset (`res(7 downto
   0)` of a process `if nReset = '0' then res(8) <= '0'; elsif
   rising_edge(Clock) ...`) is, after `proc`, an `$aldff` whose load value
   is its own output. `async2sync` drives such a cell from its own output
   while the reset is active, a loop that leaves the bits free, so the
   miter fails even for the original against itself. On such a failure,
   each side is read again, its cells split by bit range (`splitcells`),
   and each slice whose load value is its output made a `$dffe` that loads
   at the clock only while the reset is not active (it holds during the
   reset). Then the miter runs again.
4. A cosimulation of random vectors: nvc runs the original VHDL and
   Verilator the translation, cycle by cycle. The outputs are compared, and
   the toggle coverage of the inputs is recorded. So are the assertion
   reports (Verilator runs with `--assert`): in each cycle, the assertions
   that fail, by their SystemVerilog line (a translated assertion ends with
   a comment of it), severity and message. Verilator evaluates a
   combinational process on any event, and so reports its assertions in
   every cycle that their condition fails, where nvc reports them when
   the process runs, on a change of what it reads: those (the assertions
   of a postponed process) are compared as runs of cycles, each nvc report
   in a run of Verilator's and each run starting with one. A design of no output but with
   assertions is run for them alone. The reports before the first inputs
   are compared only for a design of no input, and an assertion of 4-state
   values (`===`, an x or z digit) is not compared, since two-state
   Verilator reads X as 0: each is listed, `assertion not compared (4-state
   condition)`.

The script finds yosys, the uhdm2rtlil plugin, Verilator and nvc with
`--yosys`, `--plugin`, `--verilator` and `--nvc`, else with the
environment variables `UHDM2RTLIL_YOSYS`, `UHDM2RTLIL_PLUGIN`, `VERILATOR`
and `NVC`, else on the PATH (`yosys -m uhdm2rtlil` finds an installed
plugin). For a uhdm2rtlil build tree:

```
UHDM2RTLIL_YOSYS=<uhdm2rtlil>/out/current/bin/yosys \
UHDM2RTLIL_PLUGIN=<uhdm2rtlil>/build/uhdm2rtlil.so \
  scripts/translate_check.py --surelog build/bin/surelog --work <dir> vhdl <top> <files>
```

The modes are `vhdl <top> <files>`, `mixed <MixedLangCob case>` and
`suite <list>`. tests/TranslateVhd2Sv is a project checked this way. Its
expected outputs are compared by `src/Translate/Translator_test.cpp`.

A VHDL design of more than one library is given its library maps
(`library mylib lib01/and2.vhdl;`) with `--map <file>`, or `-map <file>`
on a `vhdl` line of a suite. Surelog gets them as `-map`, and nvc
analyzes each mapped file into its library, the others into work, in
the order given.

Each tool gets the top as the files declare it, found by name with case
ignored: `entity TESTCASE` (given as `testcase`) is the translation's
`module TESTCASE`, and `module ADD_SUB` its `entity ADD_SUB`, read by yosys
as `add_sub`. An escaped `module \1dff` is the translation's extended
`entity \1dff\`, which nvc's `-e` does not take: lint analyses it, and the
cosimulation's test bench elaborates it. The test bench names std.textio's
`output`, `line` and `text` by their selected names, so that a port named
`output` does not hide them.

Known limits of the reference: the model of an integer `out` port has no
initial value, where VHDL starts it at `T'left`; the translation starts it
there (nvc agrees), so the miter, which starts both from zero, differs on
such a port while the cosimulation is equal (GhdlSynthCob int_test).

## -sv2vhd: SystemVerilog to VHDL

`src/Translate/SvToVhdl.cpp` prints VHDL-2008 from the folded model of each
module; an entity `<module>` and an architecture `sv`. The output directory
also gets `sv2vhd_pkg.vhd`, the functions the translations call, first in
`translated.f`.

- **Types.** A bit (`logic`, `reg`, `wire`, `bit`) is `std_logic`, a packed
  one-dimensional vector `std_logic_vector` of the same range. A parameter
  of type `int` / `integer` (or none, of an unsized value) is an `integer`
  generic, a localparam a constant. A literal value of an `int` parameter
  is the two-state 32-bit value the parameter holds (IEEE 1800-2023 6.11,
  5.7.1): an X or Z bit is 0, the bits beyond 32 are dropped
  (`32'hdeadbeef` is -559038737), `'1` is all ones (-1 of `int`), and an
  `int unsigned` stays unsigned (refused beyond 2**31 - 1, which a VHDL
  `integer` does not hold). An `integer` is 4-state: a value of X or Z bits
  is refused there.
- **`$unit` parameters.** A parameter declared outside any module that a
  module reads (and one whose value such a parameter reads) is translated
  in the module: an integer one is its value where it is read, the ports
  too, which no declaration of the architecture can reach; one of a
  vector type is a constant of the architecture, refused when a port
  declaration reads it. One the module does not read is left out, and a
  parameter of the module hides the `$unit` one of its name (23.9).
- **Vector parameters.** A parameter of a bit or vector type,
  `parameter logic [7:0] K = 8'hA5`, is a generic of that type,
  `K : std_logic_vector(7 downto 0) := "10100101"`, read as an object of
  that type (a select of it too); a localparam a constant. Of no type and
  a sized value, `parameter P = 4'h3`, it is a vector of the value's width
  (IEEE 1800-2017 6.20.2). Of no type and a packed range, `parameter
  [3:0] M` (an `int_typespec` of that range in the model), it is a vector
  of the range, as `logic [3:0]` (`{2{M}}` is `M & M`, eight bits), and
  `parameter signed [7:0] P` a signed one, sign-extended where it is
  read (its value of integers, `-8'sd3`, is its two's complement bits).
  The value is a literal, an expression of integers, or else the one
  value of the elaborated instances (a replication, a pattern, a cast);
  an override is a literal of the generic map, or an expression of the
  generics of its module (Instances). As an integer (a bound, a generate condition) it is
  `to_integer(sv_u(K))`, up to 31 bits. Of more than one packed
  dimension, `parameter logic [7:0][3:0] X`, it is one vector of all its
  bits, as a signal of them (Packed arrays); its value may be an ordered
  pattern (`'{4'h1, 4'h2}`, the first element in the highest bits) or a
  concatenation of sized literals. A vector parameter of a package that a
  module selects of or reads by name, `pk::T[i]`, `pk::U`, is a constant
  of the architecture, `pk_T`, of its value; one that is signed, of a
  structure or an enumeration is refused there, and so is a name `pk_T`
  that the module declares. Refused: a signed one of a type
  (`logic signed`), a width that is a parameter,
  a value of X or Z bits, and of no type an override of another width or
  sign (it would change the generic's type).
- **Structure and enumeration parameters.** A parameter of a packed
  structure or union, `parameter s_t P = '{a: 4'h3, b: 8'h21}`, is a vector
  parameter of its bits, the first member in the highest ones; a member
  select of it is a slice (`P.a` is `P(11 downto 8)`). Its value is an
  assignment pattern of the members in order, or by name with a `default:`
  (a structure member takes a fill, `'0` or `'1`, of its default), a cast
  `s_t'(12'h5A5)`, a literal, or else the one value of the elaborated
  instances (a parameter of a package, `pk::DEF`). A parameter of an
  enumeration of a vector base, `parameter pad_e T = A`, is a vector of its
  base, its value the constant's bits. Refused: an unpacked structure, a
  pattern keyed by a type, and an enumeration of no base type (`int`).
- **Assignment patterns.** A pattern that an assignment, a declaration's
  initializer or a `return` gives a value of a packed type, `s = '{a: x,
  default: 1'b0}`, takes the type of its target (IEEE 1800-2017 10.9) and
  is the concatenation of its elements, each assigned to its member or
  element. Of a packed structure the members are in order or by name,
  the first the highest; of a packed array of bits the elements are in
  order from the left bound, the highest, or by a decimal index. A
  `default:` sets each member or element no key names, a vector of one
  dimension or a bit as a whole (`'{default: s}` of `logic [3:0]` is four
  copies of `s`), and each element of an array of more dimensions
  (`sv_rep`). A member or element may be a pattern of its type, and a
  branch of a conditional a pattern of the target's (`c ? '{default: 1'b1}
  : x`). Refused: a pattern whose context gives no type (an operand, an
  argument, a port connection), of a target that is a part select or a
  select of a packed array, or of an unpacked type, of a union or an
  enumeration, of a width of a parameter, keyed by a type or by an index other than a decimal literal,
  of another number of elements than the type's or with a member or index
  it does not have or gives no value, and a default of another value
  than 0, `'0` or `'1` for a member of a structure or a packed array type
  (the tools differ: Verilator sets it as a whole).
- **Signed values.** A signed vector and an object of an integer type
  (`int`, `integer`, `shortint`, `longint`, `byte`) are `std_logic_vector`s
  of their bits (`31 downto 0` for an `int`). An expression is signed when
  its operands are (IEEE 1800-2017 11.8.1: a signed object, an unsized
  decimal or `'s` literal, an integer parameter, `$signed`); a select, a
  concatenation and a relation are unsigned, as is `$unsigned`. In a signed
  context each operand is sign-extended to the width of the context, in an
  unsigned one zero-extended (11.8.2). Of signed operands, `<` `<=` `>`
  `>=`, `/`, `%` and `>>>` are the signed operations (`sv_lts`, `sv_divs`,
  `sv_mods`, `sv_sra`); `+` `-` `*` and the bitwise operators give the same
  bits either way. A 2-state object (`bit`, `int`, `shortint`, `longint`,
  `byte`) and a 2-state output port start at 0 (6.8), a `std_logic` at
  `'U'`. A declaration's initializer that reads a signal (`logic v = a;`, a
  value at time 0 only) is refused.
- **Initial processes.** An `initial` process of constants sets values at
  time 0: the translation runs it and gives each object it sets that
  value in its declaration, `signal r : std_logic_vector(3 downto 0) :=
  "0101"`, an array an aggregate `(0 => "0001", ..., others => (others =>
  'X'))`, an output port a default (`fl : out std_logic := '1'`). It is a
  sequence of assignments (blocking or not) of constants, parameters and
  loop variables to signals and elements of arrays, `if` of constant
  conditions and `for` loops of constant bounds. A parameter is read at
  its value here only when no instance overrides it.

  One whose values are not constants, one that reads a signal or declares
  a variable, is a VHDL process that runs once and then waits forever
  (`process ... begin ... wait; end process;`). As in a combinational
  process, each signal it writes is a variable of the process, which
  starts from the signal and sets it at the end, so its blocking
  assignments read what they wrote. A static variable of its block may
  take an initializer that reads a signal: it is set at the block's entry,
  where the signals still have their initial values. Its statements are
  the ones a process translates (so a `$display` or a delay is refused, as
  in a process).

  Refused, each by its name: of the constant form, a delay or an event
  control, a system task (`$display`, `$readmemh`), a part of a vector, a
  statement it does not run (`case`, `repeat`, a call), an object two
  initial processes set, an input port, and an object that a process that
  is not clocked or a continuous assignment also writes (an `always
  @(...)` does not run at time 0, a VHDL process does). Of the process
  form, a signal another process or a continuous assignment also writes,
  a clocked one too: two VHDL processes are two drivers, which a
  `std_logic` resolves to `'X'` where they differ. One process could run
  the initial statements and then loop on the other process's body
  (exact for an edge or `@*` sensitivity), but no design of the corpora
  needs it yet (sv-tests `sv_initial_undriven_value` would need one of
  three processes), so it is refused. `read_uhdm` keeps such a value in the VHDL but not of every SV
  initial process (uhdm2rtlil #2520), so `translate_check.py`'s formal
  check can fail where the values at time 0 differ only on the SV side;
  cosim checks them.
- **Undriven output nets.** An output port of a `wire` (or `tri`) net
  that nothing drives is Z (IEEE 1800-2023 6.6.1), where a VHDL `out`
  port starts at `'U'`; its port takes the default `'Z'` (`(others =>
  'Z')`). A net is undriven when no continuous assignment, process or
  instance connection of its module writes it, no hierarchical path of the
  design ends in its name, and the module has no generate block. An output
  variable (`output logic`) with no value stays `'U'`, the X it is in
  SystemVerilog.
- **Display and severity tasks.** `$display` and `$write`, and their
  `b`, `o` and `h` forms, write their text to `std.textio.output`
  (`$display` ends it with `LF`); `$info`, `$warning`, `$error` and
  `$fatal` are `report` statements of severity `note`, `warning`, `error`
  and `failure` (IEEE 1800-2023 20.10), `$fatal`'s finish number left
  out. Their arguments are formatted as in 21.2.1: a string literal is a
  format whose specifiers take the next arguments, and any other argument
  is its value in the task's radix. `%d` is right-justified in the width
  of the largest value of the argument's bits (with a sign column if
  signed), `%0d` has no padding, `%Nd` pads to N. `%h`/`%x`, `%o` and `%b`
  give every digit, and with `0` drop the leading zeros. A digit is `x`
  when all its bits are X, `X` when only some are, and `z`/`Z` the same
  way for Z. `%c` is the character of the low 8 bits, `%s` a string
  literal's text, `%%` a `%`. The escapes `\n`, `\t`, `\\`, `\"`, `\v`,
  `\f`, `\a`, an octal code and `\x` are their characters. The functions
  are `sv_fmt_d`, `sv_fmt_r` and `sv_fmt_c` of `sv2vhd_pkg`. An initial
  process with one of these tasks is a process that runs once (Initial
  processes). Refused, each by its reason:
  - a task in a function or a task;
  - a task in a combinational process: a VHDL process also runs at time 0
    and on each delta cycle, so it would print where the SV process does
    not;
  - `$monitor` and `$strobe`, which print at the end of a time step;
  - `%t` and values of `$time` (family 4, with time);
  - `%f`, `%e`, `%g` (reals, family 4);
  - `%m` and `%l` (the hierarchical name of the scope);
  - a field width other than `0` on anything but `%d`;
  - `%s` of anything but a string literal (strings, family 4);
  - the other system tasks.

  `$error` does not stop the simulation (20.10), and nvc goes on after
  one too. Verilator stops at its first `$error` unless it is run with
  `+verilator+error+limit+N`, so the cosimulation passes that.
- **X and Z.** A literal of X or Z bits (`1'bz`, `4'b1x0z`, `'z`) is an
  `unsigned` of `'X'` and `'Z'` bits (`unsigned'("1X0Z")`, of an unsized
  fill `unsigned'((w) - 1 downto 0 => 'Z')`); a leftmost X or Z extends a
  sized literal (5.7.1). `sv_sel` merges the two values of an unknown
  condition bit by bit, as `?:` does (11.4.11), so `oe ? d : 'z` is a
  tri-state drive.
- **Inout ports.** An `inout` port of a net is a VHDL `inout` of
  `std_logic` (resolved, as the SystemVerilog wire is), and an instance's
  `inout` port is connected to a net or to an `inout` port of its parent.
- **Concurrent assertions.** `assert property`, `assume property`,
  `cover property`, `restrict property` and checker instances are no
  logic of the design and
  VHDL has no form of them here: each, of the module or of one of its
  generate blocks, is left out with a warning (UH0776, `Left out of the
  translation: concurrent assertion dropped (assert property)`, at its
  place in the source) and a comment at the top of the architecture's
  statements, `-- sv2vhd: dropped concurrent assertion (assert property)
  at dut.sv:17`.
- **Immediate assertions.** `assert (C);` and `assert (C) else $error("...");`
  become the sequential `assert C report "..." severity error;`, followed by
  a comment of the source line (`-- dut.sv:12`). The severity is that of
  the failure's system task: `$info` is `note`, `$warning` `warning`,
  `$error` (and no failure action) `error`, `$fatal` `failure` (its finish
  number is not reported). The message is kept: `\"` and `\\` are their
  characters, `%%` is `%`. An X or Z condition fails, as in
  SystemVerilog. The label is dropped.
  - In a clocked process the assertion stays in place: it reads the values
    at the edge in both languages.
  - In a combinational process (`always_comb`, `always @*`), a VHDL
    assertion in place would report the values of each delta cycle: the
    inputs before the logic settles, an output's initial `'U'` at time 0.
    So the assertion goes to a `postponed process`, run once in a time
    step, on its last delta cycle, under the conditions of the `if` and
    `case` branches around it (`if s then assert ...; end if;`). It is
    sensitive to what the process reads (for `always_comb`, except what it
    writes, 9.2.2.2.1), and for `always_comb` it also runs at time 0, on
    the values that time 0 settles to. VHDL's initialization runs every
    process, postponed ones too, on the initial values: so the postponed
    process tests `sv_t0`, a signal that turns true in the first delta
    cycle of time 0 (and that an `always_comb` process waits on). That
    is what a deferred assertion reports (16.4): of the executions of a
    time step, only the last one's report matures. So `assert #0` and
    `assert final` are translated the same way, and the same way in place
    in a clocked process, which runs once a time step.
  - Refused: a pass action, a failure action that is not one of those four
    tasks or of more than one statement, a message of format arguments, a
    format specifier or another escape; in a combinational process, a
    condition, its own or of an `if` or a `case` around it, that reads a
    variable of the process (an object it writes) or of a loop, and an
    assertion in a loop; an assertion in a function or a task.
- **Casts.** A cast `T'(x)` (6.24.1) is x as if assigned to an object of
  the type: x is evaluated at the wider of its width and the type's, then
  truncated. A size cast `N'(x)`, `W'(x)`, `(W)'(x)` or `$clog2(W)'(x)` keeps the
  signedness of x, and its size may be a generic. A cast to `int`,
  `integer`, `byte`, `shortint`, `longint`, `logic`, or a vector type or
  typedef of bits, has the type's width and signedness. A cast to a 2-state
  type (`int`, `bit`, ...) makes an X or Z bit 0 (`sv_2s`). A cast to a type
  parameter (the definition holds its default, not the instance's type), to
  a structure or an enumeration, and a size that is not positive, are
  refused. So is a reference to a parameter that the translation does not
  declare, such as a package parameter of a structure type.
- **Interfaces.** An interface is flattened into the modules that use
  it, and its file is written with only a comment saying so. A member of
  an interface instance `u` is a signal `u_<member>`. A member of an
  interface port `b` is a port `b_<member>`, with the direction its modport
  gives the member. A modport `output` that the module leaves alone is no
  port, since another module drives it. Without a modport, the direction
  comes from the module's use of the member, and of the instances it
  connects the port to: `out` if written, `in` if only read, no port if
  unused. A connection `.b(u)` maps each member port to the parent's
  member. These are refused by name: a flattened name that is another
  declared name (VHDL does not tell case); a member that its modport
  declares an `input` and the module writes, or an `output` that it reads
  without writing; a member with two writers; an interface whose
  parameters do not have the same integer values at each of its
  instances. With the same values, the members are flattened at them:
  `bus_if #(.W(8)) u()` gives `u_data : std_logic_vector(7 downto 0)`, and
  a port of `bus_if` gives the same width. A member of a packed structure
  type is the vector of its bits, as in a module: `u.req.wdt` is the slice
  `u_req(7 downto 0)`. Also refused: an interface with
  ports, logic (continuous assignments, processes, functions,
  tasks, clocking blocks, assertions), arrays, or members with an initial
  value or that are not vectors of bits or of a packed structure, union or
  enumeration type; and arrays of interfaces,
  generic `interface` ports and modport expressions.
- **Functions and tasks.** A function of the module is a pure VHDL
  function of its architecture, and a task (or a `void` function) is a
  procedure. Their arguments, variables and result are named
  `<function>_<name>` (the result `<function>_res`), each vector of them
  with a subtype `<function>_<name>_t` whose `'length` sizes it. A call is
  sized like a read of the result, each argument as an assignment to its
  formal. A `return` assigns the result and returns. The variables of a
  static function start at X (or 0 if 2-state) at each call, as those of
  an automatic one; an initializer is refused there (SystemVerilog
  evaluates it once), and evaluated at each call in an automatic one. A
  task is called from a combinational process: an output argument is a
  whole object of the width of its formal. Refused: a function or task that
  reads or writes a signal of its module (a pure function reads none, and
  a concurrent statement is sensitive only to its own expression), a task
  call in a clocked process, an `inout` or `ref` argument, an argument
  default, a result or variable that is not of bits (`real`, `string`, an
  array, a structure).
  - **Calls out of a process.** A function of the module is called from a
    generate block too.
  - **Functions of a generate block.** A function of an `if` generate
    block is a function of the VHDL generate statement's declarative part.
    It is taken from the elaborated scope, since the definition holds none,
    and only for a module of one instance.
  - **Calls in ranges.** A range that calls a function (`wire [f(0)-1:0]
    x`, a port's too) takes the bounds the elaboration computes. A VHDL
    port cannot call an architecture's function.
  - **Calls in initializers.** An object whose initializer calls a
    function is declared after the functions.
  - **Refused:**
    - a function of a for generate block, or of a module of more than one
      instance;
    - a function of a generate block whose text names a parameter an
      instance may set, or a local parameter computed from one: its
      elaborated body holds one instance's value;
    - a range that calls a function when it reads such a parameter, or
      when a function of the module names one, or when its value differs
      between instances.
- **Variables of packages.** A variable of a package (`logic [3:0] c;` in
  `package pk`) is one object that every importer shares, so it becomes a
  signal of the VHDL package `pk`. Modules use it by its selected name,
  `work.pk.c`.
  - Its initializer, of constants, is the signal's initial value. So is
    the constant value that one initial process of a module of one
    instance gives it at time 0.
  - It is translated only when it has at most one writer in the whole
    design: one continuous assignment, or one clocked process, of a
    module of one instance. A VHDL signal of several drivers resolves
    them, where SystemVerilog's last write wins.
  - A combinational process cannot write it: the process variable that
    stands for a written signal has no selected name.
  - Refused: a variable that is not of bits (a structure, an array), and
    a variable of more writers. A use of such a variable is refused with
    the reason. A package function that reads one is refused as a
    function that reads a signal, since a pure function reads none.
- **Functions of packages and of `$unit`.** The functions of a package
  `pk` are those of a VHDL package `pk` (declarations, then a package
  body) in the translation of its file, with the parameters of integer or
  bit-vector values of `pk` as its constants, in source order. The
  functions declared outside any module are those of a package
  `<file stem>_unit` of their file. They are translated as a module's, once,
  whether a module calls them or not. A call, an imported one too
  (`import pk::*; f(x)`), is qualified: `work.pk.f(x)`. A function that
  cannot be translated is left out with a warning (UH0776), and a call of
  it is refused, naming the reason. Refused: a package named as a module
  (both would be design units of `work` of one name).
- **For loops.** `for (int i = A; i < B; i++)` in a process or a function
  is a VHDL `for sv_loopN in A to B - 1 loop`, `downto` for `>` / `>=`;
  the bound may be on either side of the comparison, the step `i++`,
  `i--`, `i += 1`, `i = i + 1` (or their decrements). The bounds are
  integers of constants and parameters. The variable is an `int` or an
  `integer` (an `int unsigned` too), declared by the loop or out of it
  when only loops over it read and write it (`integer i;` of a module or a
  function, whose value after the loop is not read): an integer in the
  body's expressions. A bit or part select it indexes is a constant select
  where its value stays in the vector at both ends of the loop (the
  bounds constants that no parameter changes); elsewhere a bit select is
  one at a signal index (a bit beyond the vector reads X), an indexed part
  select one of a signal base, a part select is refused, and an array
  index must stay in the array. Refused: a body that writes the variable, a
  loop over the variable of a loop around it, another condition or step,
  a variable read or written out of its loops, and of an unsigned variable
  a difference that may go below 0 or a division.
- **Selects of integers.** A bit or part select of a loop variable, a
  genvar, or a parameter of 32 bits (of the type `int` or `integer`, or
  of no type and a value of integers), `i[2:0]`, `k[1]`, `P[4:0]`, is a
  select of its 32-bit two's complement value, `sv_int(i, 32)(2 downto
  0)`. A bit select at an index that may leave the 32 bits is
  `sv_bitsel` (X beyond them). A part select is of constant bounds in
  `[31:0]`; they may be generics (`P[W-1:0]`), and at a value that leaves
  the 32 bits the VHDL elaboration stops. Refused: a parameter of no type
  that an instance sets to a sized value (it takes the value's type,
  6.20.2), bounds beyond `[31:0]` or against its
  direction, bounds that read a loop variable, and an indexed part
  select.
- **Variables of blocks.** A variable declared in a block of a process
  (`begin : b logic [3:0] t; ... end`, named or not, at any depth) is a
  variable of the VHDL process, of its SystemVerilog name; it is written
  with `:=`, in a clocked process too (a write is seen at once, as of a
  blocking assignment), and a combinational process is not sensitive to
  it. A static variable keeps its value from run to run, as a process
  variable does; its initializer, of constants and parameters, is its
  initial value. An automatic one is set at each entry of its block: to
  its initializer, else to X (0 of a 2-state type). Refused: a name that
  another object of the architecture or of the process has (VHDL has one
  name space; two blocks of a process that declare the same name are
  refused too, as is a name of the form `v_<signal>` or `sv_...`), a
  non-blocking assignment to it, a variable that is not of bits, a static
  one whose initializer reads a signal, and a block of a function or a
  task that declares variables.
- **Generate.** `for (genvar i = A; i < B; i++) begin : b` is
  `b : for sv_b_i in A to B - 1 generate`, of the loop heads and bounds of
  the for loops above; `if (c) A else if (d) B else C` is one
  `if ... generate` per branch, `if c`, `if not c and d`,
  `if not c and not d` (no VHDL-2008 `else generate`), since a signal the
  branches write has one driver. A condition is of integers: parameters,
  literals, their relations and `!`, `&&`, `||`. A block keeps its name,
  an unnamed one is `sv_genN`; a name it shares with another (VHDL ignores
  case) is refused. A block holds bit and vector declarations of no
  initial value, continuous assignments, processes and nested generate
  statements.
  - **Nets of a block.** The definition drops a net declaration of a
    generate block (`wire t;`, `wire [1:0] u;`), so a net is taken from
    the elaborated scopes of the block, of their type: it must be the same
    in each scope (each iteration, each instance), a bit or a vector, and
    of a text that names no parameter, genvar or type (the scopes hold one
    value of each, not the expression). A name that only the whole left
    side of a continuous assignment of the block names (`assign v = a;`)
    is an implicit net (IEEE 1800-2017 6.10), a `std_logic`. Refused: a
    net of a block of no name (its scopes are found by the names of the
    blocks), an implicit net under a `` `default_nettype `` other than
    `wire` (the last directive before the module in its file, else any
    other source's), a select of an undeclared name (`tmp[i]`), and a
    net that is not of those types. A refused net is refused at its
    first use, by its reason.
  - **Instances of a block.** An instance in a generate block is an
    entity instantiation in the generate statement, as of the module
    (Instances), its elaborated instances those of the block's scopes:
    an override of the loops' genvars is of their loop parameters
    (`.K(k + 1)` is `K => (sv_gb_i + 1)`), and each override and
    connection is checked at each scope's instance, its genvars at that
    scope's values. The two branches of an `if` may elaborate as scopes of
    one name (both `genblk1`, or one label): an instance of a branch is of
    the elaborated instances where the conditions of the branches around
    hold. Refused: an instance in generate blocks of no name whose scopes
    are of several names (not told apart), in a branch whose condition is
    not known at an instance, in a block that no instance elaborates (a
    branch taken at none of the module's instances: its values are
    checked at none), a positional override that the model leaves of
    no name (`#(8)` in a generate block), an interface instance in a
    generate block, and an instance of a module of an interface port (its
    members' directions are of the module's instances). An instance of a
    `generate ... endgenerate` region of the module is of the module.
  Refused: a combinational process in a for generate (it would
  drive the whole of each signal it writes), a declaration of a `generate ... endgenerate` region of the
  module, a condition that reads a signal, a loop over the genvar of a
  loop around it, and a block that the definition does not hold where its
  elaborated instances do (`-checkfolded`).
- **Packed structures, unions and enumerations.** A packed `struct` or
  `union`, and an `enum` of an unsigned base (`enum logic [1:0]`), is the
  `std_logic_vector` of its bits: `(w-1 downto 0)` for a structure or a
  union, the base's range for an enumeration. A member `s.f` is the
  constant slice of `f` in that vector (the last member at bit 0, a
  union's members at bit 0), `s.f[i]` / `s.f[l:r]` a constant select of it;
  an enumeration constant is its value at the width of its type. The
  members' bounds are constants that no parameter of the module changes. An
  unpacked structure or union, a tagged union, a union of members of two
  widths, an enumeration of base `int` (signed) and a member select at a
  signal index are refused. A member of an element of an unpacked array of
  them, `q[i].f`, is the slice of the element, `q(i)(3 downto 0)`; the
  element's index is as for any element (written at a signal index in a
  process only, guarded by the test that it is known). A port of such a
  type is a vector port, connected as a vector of its bits; a signed one is
  refused.
- **Writers of disjoint bits.** A signal of several writers (continuous
  assignments, processes) is kept when each writes static bits that no
  other writes: members of a packed structure, constant selects of a
  vector `[n:0]`. A process writes back only its own bits
  (`r(14 downto 12) <= v_r(14 downto 12)`), since a VHDL driver of a static
  slice drives only those bits, where a dynamic one drives all of the
  signal. Refused by name: two writers of the same bits, and a writer of
  bits that are not static (all of the signal, or a select at a dynamic
  index); also a signal of several writers in a generate scope, or that an
  instance's port connects to.
- **Packed arrays.** A packed vector of more than one dimension,
  `logic [3:0][7:0] a` (`byte_t [1:0] c` of a vector type), is the one
  `std_logic_vector` of all its bits, `(31 downto 0)`: the first
  dimension's highest element in the highest bits, as SystemVerilog lays
  it out. A select `a[i]`, `a[i][j]`, `a[i][7:4]`, `a[2:1]`, `a[1 +: 2]` is
  the slice of its bits; at an index of constants, parameters and loop
  parameters, a slice of that vector (`a(15 downto 8)`). Its bounds may be
  parameters (`[N-1:0][W-1:0]` is `(N * W - 1 downto 0)`). A read at a
  signal index is a function of the architecture (`sv_pkN`), X at an
  unknown index or one beyond its dimension. A write at a signal index, in
  a process, is a loop over the indices of its dimension that writes the
  one the index is, so none at an unknown index or one beyond its
  dimension. Refused: a continuous assignment at a signal index, an
  indexed part select of a signal base, a select of a member of more than
  one dimension, of an element of an unpacked array, and a constant index
  beyond its dimension. An index beyond an inner dimension reads X, where
  `read_uhdm` reads the next element (uhdm2rtlil #2512) and Verilator writes
  it, so `translate_check.py` can report such a case as different.
- **Arrays.** An unpacked array of one dimension of bits or vectors, of
  constant bounds, `logic [3:0] mem [4]`, is a signal of its own array
  type, `type mem_type is array (0 to 3) of mem_elem`. An element is read
  and written at a constant index in the array, or at a signal index of a
  constant width whose every value is an index of the array (`[0:N-1]` with
  N >= 2**width): VHDL stops at an index out of range. Any other index, a
  slice, a whole array, an initializer and more than one dimension are
  refused. An array port has its types in a package of the file,
  `<module>_types`, since an entity cannot see its architecture's
  declarations. Their bounds are literals (in a module with generics, an
  array port whose bounds depend on a parameter is refused), and a
  connection of an instance to an array port is refused. At an unknown (X)
  index a write does nothing, as in SystemVerilog; a read gives the element
  0 where SystemVerilog gives X (numeric_std's `to_integer`), a difference
  in simulation only. `translate_check.py` reports a cosim run with such an
  index after time 0 as `metaindex`, neither equal nor different.
- **Widths.** A SystemVerilog expression is sized by its context. Each
  operand of an operator whose width the context gives (`+ - * / % & | ^ ~
  ?: <<`) is extended or cut to the width of the context (the wider of the
  target and the expression; the widest operand of a relation), as a
  numeric_std `unsigned`, before the operation; the result is cut to the
  target. A relation, a reduction and a logical operator are one bit. An
  expression of unsized literals and parameters only is a VHDL integer,
  its 32 bits extended to the context; in an unsigned context an
  operation of them is of the context's width, of its operands first
  extended (`wide == -1` holds for a 64-bit `wide` of all ones).
- **X.** A relation with an X or Z operand is X, a condition that is X takes
  the else branch, `?:` with an X condition merges its operands bit by bit,
  a division by zero is X, a read beyond a vector is X and a write beyond
  it does nothing.
- **Processes.** `always_ff` / `always @(edge)` is a clocked process: one
  edge, with at most one asynchronous reset that the first `if` tests.
  `always_comb` / `always @*` is `process (all)` whose blocking assignments
  are to variables, copied to their signals at its end (a read after a
  write sees the new value). `case` is an `if` chain of `==` at the widest
  of the selector and the items.
- **Hierarchical references.** A path is translated where it is a
  signal or a port of the translation. A net of a generate block that
  the module's own statements name by its path, `gb[1].x`, `nb.y`, is a
  signal of the architecture, `sv_g_gb_x`, of a dimension per loop of the
  path (`array (0 to 2 - 1) of std_logic`, of the loops' ranges), and the
  block declares its net as an alias of its element (`alias x :
  std_logic is sv_g_gb_x(sv_gb_i)`), so that both name one signal. A read
  of an object of an instance that is not a port, `u.r`, of bits of a
  type of no parameter, is an output port of the instance's entity,
  `sv_xmr_r`, of the object's value, connected to a signal of the
  module, `sv_x_u_r` (an instance that does not read it leaves it open).
  Refused, each by what it names: a path in a generate block, an upward
  or absolute path (`top.mode`), a generate block of no name
  (`genblk1.t`), a select of a net named by its path (`u.t[0]`,
  `gb[0].x[1]`), a write through an instance (`assign u.f = 1`) or in a
  process to a net of a generate block, a loop range that reads an outer
  loop's index, a net of two types in the blocks that declare it, and a
  path of other objects.
- **Instances** are entity instantiations. In a module of no parameters,
  an instance's parameter values are read from the elaborated instances,
  each a literal of the generic map. In a module that has parameters, an
  override is the definition's expression of the module's generics, so
  that the entity stays generic over them: `.D(N + 1)` is `D => (N + 1)`
  for an integer parameter, and an expression of the generic's width,
  `std_logic_vector(...)`, for a vector one; an override of only
  constants is its literal. A local parameter of the child, a constant of
  its architecture, is never in the generic map. An override's value at
  each elaborated instance of the module is checked against the elaborated one, and a connection's widths
  at each of them (a port `[D-1:0]` on a signal `[N:0]`). Refused: a
  value at an instance that the definition does not hold (a `defparam`,
  a default of other parameters the translation does not compute), an
  override of an integer that is not an integer expression of the
  generics, an override of a parameter of no type by an expression of
  parameters (its value would give its type), a connection of another
  width at one instance, and an expression connected to a port whose
  width an override sets. The connections are the definition's,
  checked against the elaborated instances': one it does not hold is
  refused, as an instance output on an input port of the module, which
  VHDL does not let it drive. An empty positional connection, `(q, ,
  clk)`, is `open` at its place, and `.name` the object of its name. A
  reference is compared by name (one to a parameter as a value); an
  operation by its operators and the objects it reads, since the
  definition cuts one in some positional connections (Surelog #4972:
  `sub u (c, a & b, b, y)` holds `a`).
  An instance that a configuration binds to another module (IEEE
  1800-2023 33.4: `instance dut.u use work.alt`, a cell rule, a liblist)
  is refused: the elaborated instance is of that module, but the entity
  of its parent, shared by all of the parent's instances, cannot hold the
  binding of one instance path. A configuration that keeps the module
  the source names is translated.
- **Refused for now:** 4-state literals, the arrays the above does not
  cover, the structures, unions and enumerations the above does not cover
  (a signed one among them), a signed cast `signed'(x)`, the functions and
  tasks the above does not cover, a `highz0` / `highz1` drive strength,
  the generate constructs the above does not cover, the loops the above does not cover (`while`, `repeat`,
  `forever`, `foreach`, `break`), the `initial` processes the above does
  not cover, `final`, `casez` / `casex`, `unique` / `priority`,
  the interfaces the above does not cover, the package contents the above
  does not cover (their types and parameters are folded into their
  uses), primitives, arrays of instances, supply nets, vector
  ranges with a negative bound, an `inout` port that is not a net or that
  is connected to anything but a net or an `inout` port, delays, a port
  expression
  (`.a(n)`, `.a({x, y})`: a VHDL port is its object).

The folded model of a definition loses some declarations (the signedness
of some objects, a port's initial value; `-checkfolded` counts them): the
translator cross-checks each object against the elaborated instances, and
refuses where they differ.

`scripts/translate_check.py sv <top> <files>` (and `sv` lines in a suite)
checks it the same way: the original read by uhdm2rtlil against the
translation in a miter, a control miter of the original against itself, and
Verilator on the original against nvc on the translation.
