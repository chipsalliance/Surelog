-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_59.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-059): the classes of formal generic types -- a
-- SCALAR type (`type t is <>`: "=", "<", minimum, maximum), a DISCRETE
-- type (`type t is (<>)`: 'pos, 'succ, ordering) and an INTEGER type
-- (`type t is range <>`: "+", "-", "*", "/", abs, unary minus) -- as the
-- generics of components bound to entities (the integer type by an
-- entity instantiation: nvc 1.23.1 rejects it through a component),
-- mapped to integer, to character and to an enumeration, and to an
-- outer generic type (`t => t1`, as u4 / u7a / u9a did upstream).  The upstream assertions over signals of the
-- generic types became the entities' outputs; the values come from `in`
-- ports, and each check_<n> port is TRUE for every input.  (Physical,
-- floating, access and file generic types are not synthesizable and are
-- dropped.)
-- EXPECTED TO FAIL: check_2 and check_4 are not proven on read_uhdm's
-- netlist: minimum / maximum of characters compare signed (uhdm2rtlil
-- #2266), and abs of a narrow integer-range value is taken at its width
-- (uhdm2rtlil #2265).
entity c1 is
    generic ( type t is <> );
    port ( x, y : in t; lo, hi : out t; lt, eq : out boolean );
end entity;

architecture test of c1 is
begin
    lo <= minimum(x, y);
    hi <= maximum(x, y);
    lt <= x < y;
    eq <= x = y and x <= y and x >= y and not (x /= y);
end architecture;

entity c2 is
    generic ( type t is (<>) );
    port ( x : in t; pos : out integer; nxt : out t; is_last : out boolean );
end entity;

architecture test of c2 is
begin
    is_last <= x = t'high;
    nxt <= t'low when x = t'high else t'succ(x);
    pos <= t'pos(x);
end architecture;

entity c3 is
    generic ( type t is range <> );
    port ( x, y : in t; s, d, m, q, a, n : out t );
end entity;

architecture test of c3 is
begin
    s <= x + y;
    d <= x - y;
    m <= x * 2;
    q <= x / 3;
    a <= abs(x);
    n <= -x;
end architecture;

-- An outer entity whose generic types are passed on to the components.
entity outer is
    generic ( type t1 is <>; type t2 is (<>); type t3 is range <> );
    port ( x1, y1 : in t1; lo1 : out t1;
           x2 : in t2; nxt2 : out t2;
           x3, y3 : in t3; s3 : out t3 );
end entity;

architecture test of outer is
    component c1 is
        generic ( type t is <> );
        port ( x, y : in t; lo, hi : out t; lt, eq : out boolean );
    end component;

    component c2 is
        generic ( type t is (<>) );
        port ( x : in t; pos : out integer; nxt : out t; is_last : out boolean );
    end component;
begin
    u4: component c1 generic map ( t => t1 ) port map ( x1, y1, lo1, open, open, open );
    u7a: component c2 generic map ( t => t2 ) port map ( x2, open, nxt2, open );
    u9a: entity work.c3 generic map ( t => t3 ) port map ( x3, y3, s3, open, open, open, open, open );
end architecture;

entity lcs2016_59 is
    port ( a, b : in integer range -128 to 127 := 0;
           e : in character := 'a';
           lo_o : out integer;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of lcs2016_59 is
    type state_t is (idle, run, stop);
    signal st : state_t;
    signal lo, hi, s, d, m, q, ab, n, lo_x, s_x : integer;
    signal lt, eq, lt_e, eq_e, last : boolean;
    signal lo_e, hi_e : character;
    signal pos : integer;
    signal nxt, nxt_x : state_t;
    signal m3 : integer;
begin
    st <= state_t'val(abs(a) mod 3);
    m3 <= abs(a) mod 3;

    u1: entity work.c1 generic map ( t => integer ) port map ( a, b, lo, hi, lt, eq );
    u2: entity work.c1 generic map ( t => character ) port map ( e, 'm', lo_e, hi_e, lt_e, eq_e );
    u6: entity work.c2 generic map ( t => state_t ) port map ( st, pos, nxt, last );
    u8: entity work.c3 generic map ( t => integer ) port map ( a, b, s, d, m, q, ab, n );
    ux: entity work.outer generic map ( t1 => integer, t2 => state_t, t3 => integer )
        port map ( a, b, lo_x, st, nxt_x, a, b, s_x );

    lo_o <= lo;
    check_1 <= (lo = a and hi = b and lt) or (lo = b and hi = a and not lt)
               when a /= b else (lo = a and hi = a and eq and not lt);
    check_2 <= (lt_e = (e < 'm')) and (eq_e = (e = 'm'))
               and lo_e = minimum(e, 'm') and hi_e = maximum(e, 'm')
               and (lo_e = e or lo_e = 'm') and lo_e <= hi_e;
    check_3 <= pos = m3 and last = (m3 = 2)
               and nxt = state_t'val((m3 + 1) mod 3);
    check_4 <= s = a + b and d = a - b and m = 2 * a and q = a / 3
               and ab = abs(a) and n = -a;
    check_5 <= lo_x = lo and nxt_x = nxt and s_x = s;
end architecture;
