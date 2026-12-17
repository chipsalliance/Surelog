-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3447 (gather.vhdl, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: the declarations of the upstream documentation-gathering
-- case, made to compute: a generic package with a generic TYPE and a
-- generic FUNCTION returning it (instantiated twice), a mode VIEW port,
-- an integer type, a physical type with a secondary unit, a subtype, an
-- object alias, an attribute specification, a component bound by a
-- configuration specification, and a block.  (The access and protected
-- types are dropped.)  The values come from `in` ports, and each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_4 is not proven: a physical literal keeps its
-- abstract literal (Surelog #4665).
package gather_gen is
  generic (
    --  Comment for the generic type
    type gt;
    --  Comment for the generic function
    function gf (x : gt) return gt
  );
  function twice (x : gt) return gt;
end package;

package body gather_gen is
  function twice (x : gt) return gt is
  begin
    return gf(gf(x));
  end function;
end package body;

package gather is
  --  Comment for the integer type
  type int is range 0 to 7;
  constant c1 : int := 1;

  --  Comment for the physical type
  type phys is range 0 to 1000000
    units
      pu;
      --  Comment for the unit pk
      pk = 1000 pu;
    end units;
  constant c2 : int := 2;

  --  Comment for the subtype
  subtype small_t is int range 0 to 3;

  --  Comment for the alias
  alias al : int is c1;

  --  Comment for the attribute
  attribute at : integer;
  --  Comment for the attribute specification
  attribute at of c1 : constant is 5;

  type rec is record
    a : bit;
    b : bit;
  end record;

  --  Comment for the mode view
  view vw of rec is
    a : in;
    b : out;
  end view;
  constant c3 : int := 3;

  function inc (x : int) return int;
  function inv (x : bit) return bit;
end package;

package body gather is
  function inc (x : int) return int is
  begin
    return 0 when x = int'high else x + 1;
  end function;
  function inv (x : bit) return bit is
  begin
    return not x;
  end function;
end package body;

use work.gather.all;

entity leaf is
  port (v : view vw);
end entity;

architecture arch of leaf is
begin
  v.b <= not v.a;
end architecture;

use work.gather.all;

entity issue3447 is
  port ( n : in natural range 0 to 7 := 0;
         x : in bit := '0';
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

use work.gather.all;

architecture arch of issue3447 is
  package int_gen is new work.gather_gen generic map (gt => int, gf => inc);
  package bit_gen is new work.gather_gen generic map (gt => bit, gf => inv);

  --  Comment for the component
  component comp is
    port (
      v : view vw
    );
  end component;
  --  Comment for the configuration specification
  for all : comp use entity work.leaf;

  signal r : rec;
  signal i2 : int;
  signal b2 : bit;
begin
  --  Comment for the block
  blk : block
  begin
    i2 <= int_gen.twice(int(n));
    b2 <= bit_gen.twice(x);
  end block;

  r.a <= x;
  inst : comp port map (v => r);

  check_1 <= i2 = int((n + 2) mod 8);
  check_2 <= b2 = x and r.b = not x;
  check_3 <= al = 1 and c1'at = 5 and small_t'high = 3 and c2 + c3 = 5;
  check_4 <= 3 pk = 3000 pu and natural((n * 1 pk) / 1 pu) = n * 1000;
end architecture;
