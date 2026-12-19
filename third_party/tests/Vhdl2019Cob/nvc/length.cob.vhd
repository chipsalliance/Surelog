-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/simp/length.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LRM 16.2.2): 'LENGTH OF A SCALAR SUBTYPE -- an ascending
-- and a descending integer subtype, a null range, an enumeration type
-- (character'length, boolean'length), an enumeration subtype, and a
-- subtype sized by a generic -- used as values, as a loop bound and in
-- the range of an array type.  (The upstream folded integer'length, whose
-- value is outside integer's range; the subtypes here are narrower.)  The
-- values used come from `in` ports, and each check_<n> port is TRUE for
-- every input.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: Surelog
-- folds warm'length to the base type's 5 and leaves character'length
-- unfolded (Surelog #4735).
entity length_e is
  generic ( N : positive );
  port ( x : in natural range 0 to 255;
         y : out natural;
         l : out natural );
end entity;

architecture rtl of length_e is
  subtype gs is natural range 1 to N;
begin
  y <= x mod gs'length;
  l <= gs'length;
end architecture;

entity length is
  port ( x : in natural range 0 to 255 := 0;
         y : out natural;
         check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of length is
  subtype s_up is integer range 3 to 10;
  subtype s_down is integer range 10 downto 3;
  subtype s_null is integer range 5 to 4;
  type color is (red, green, blue, cyan, black);
  subtype warm is color range red to blue;
  type arr_t is array (0 to s_up'length - 1) of natural;

  function count_up (k : natural) return natural is
    variable c : natural := 0;
  begin
    for i in 1 to s_down'length loop
      if k mod i = 0 then
        c := c + 1;
      end if;
    end loop;
    return c;
  end function;

  function count_ref (k : natural) return natural is
    variable c : natural := 0;
    variable i : natural := 1;
  begin
    while i <= 8 loop
      if k mod i = 0 then
        c := c + 1;
      end if;
      i := i + 1;
    end loop;
    return c;
  end function;

  constant A : arr_t := (others => warm'length);
  signal y5, y6, l5, l6 : natural;
begin
  u5: entity work.length_e generic map (N => 5) port map (x => x, y => y5, l => l5);
  u6: entity work.length_e generic map (N => 6) port map (x => x, y => y6, l => l6);

  y <= x mod s_up'length;
  check_1 <= s_up'length = 8 and s_down'length = 8 and s_null'length = 0;
  check_2 <= color'length = 5 and warm'length = 3 and boolean'length = 2
             and character'length = 256 and A'length = 8 and A(x mod 8) = 3;
  check_3 <= y5 = x mod 5 and y6 = x mod 6 and l5 = 5 and l6 = 6;
  check_4 <= count_up(x) = count_ref(x) and count_up(24) = 6;
  check_5 <= x mod s_up'length = x mod 8;
end architecture;
