-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/dump/vhdl4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-059): the FORMAL GENERIC TYPE CLASSES of an
-- entity -- `type t1 is private`, `type t3 is (<>)` (discrete),
-- `type t4 is range <>` (integer), `type t5 is units <>` (physical) and
-- `type t7 is array (t3 range <>) of t1` (an array type generic whose
-- index and element are the earlier generics) -- each set by an
-- instance, with the predefined operations the class gives used in the
-- entity (t3'succ / 'pos, t4 "+" and 'high, t5 "+", t7's
-- indexing and 'length).  The upstream declared the generics only; the
-- incomplete `<>`, floating `range <> . <>`, access and file classes are
-- not synthesizable and are dropped.  The values come from `in` ports,
-- and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_4 is not proven on read_uhdm's netlist: C'length,
-- of a generic whose array type is indexed by an enumeration (t3 => color),
-- is not folded in Surelog's elaborated instance (Surelog #4749; uhdm2rtlil
-- #2310).
entity vhdl4_e is
  generic (
    type t1 is private;
    type t3 is (<>);
    type t4 is range <>;
    type t5 is units <>;
    type t7 is array (t3 range <>) of t1;
    C : t7;
    K : t4;
    U : t5
  );
  port ( sel : in t3;
         n : in t4;
         e : out t1;
         nxt : out t3;
         sum : out t4;
         top : out boolean;
         len : out natural;
         pos3 : out natural;
         dist : out t5 );
end entity;

architecture rtl of vhdl4_e is
begin
  e <= C(sel);
  nxt <= t3'succ(sel) when sel /= t3'high else t3'low;
  sum <= n + K when n <= t4'high - K else n;
  top <= n = t4'high;
  len <= C'length;
  pos3 <= t3'pos(sel);
  dist <= U + U + U;
end architecture;

entity vhdl4 is
  port ( s : in natural range 0 to 3 := 0;
         n : in integer range 0 to 15 := 0;
         y : out bit_vector(3 downto 0);
         check_1, check_2, check_3, check_4, check_5, check_6 : out boolean );
end entity;

architecture test of vhdl4 is
  type color is (red, green, blue, white);
  subtype nib is integer range 0 to 15;
  type dist_t is range 0 to 1000
    units
      mm;
      cm = 10 mm;
    end units;
  type tab_t is array (color range <>) of bit_vector(3 downto 0);
  constant TAB : tab_t := (x"3", x"5", x"a", x"c");

  signal sel, nxt : color;
  signal e : bit_vector(3 downto 0);
  signal sum : nib;
  signal top : boolean;
  signal len, pos3 : natural;
  signal d : dist_t;
begin
  sel <= color'val(s);

  u: entity work.vhdl4_e
    generic map (t1 => bit_vector(3 downto 0), t3 => color, t4 => nib,
                 t5 => dist_t, t7 => tab_t, C => TAB, K => 4, U => 2 cm)
    port map (sel => sel, n => n, e => e, nxt => nxt, sum => sum, top => top,
              len => len, pos3 => pos3, dist => d);

  y <= e;
  check_1 <= e = TAB(color'val(s));
  check_2 <= color'pos(nxt) = (s + 1) mod 4;
  check_3 <= sum = n + 4 when n <= 11 else sum = n;
  check_4 <= top = (n = 15) and len = 4;
  check_5 <= pos3 = s;
  check_6 <= d = 60 mm and dist_t'pos(d) = 60;
end architecture;
