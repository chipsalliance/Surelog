-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_99.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-099): the 'VALUE of a RANGE -- `x'range'value`
-- and `natural'range'value` are records with the fields left, right and
-- direction (of the new STD.STANDARD type RANGE_DIRECTION) -- read by
-- field, compared with a record aggregate, and used as a bound inside a
-- function of an unconstrained formal and in an entity sized by a
-- generic.  (`'reverse_range'value` is dropped: nvc 1.23.1 gives it the
-- value of 'range'value.)  The bits selected come from `in` ports,
-- and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_3 to check_5 are not proven on
-- read_uhdm's netlist: Surelog does not fold 'range'value (Surelog
-- #4736).
entity lcs2016_99_e is
  generic ( HI, LO : natural );
  port ( x : in bit_vector(HI downto LO);
         msb, lsb : out bit;
         dir : out range_direction;
         w : out natural );
end entity;

architecture rtl of lcs2016_99_e is
  -- (x(x'range'value.left) on the port itself crashes nvc 1.23.1's
  -- analysis; the bounds go through constants.)
  constant L : natural := x'range'value.left;
  constant R : natural := x'range'value.right;
begin
  msb <= x(L);
  lsb <= x(R);
  dir <= x'range'value.direction;
  w <= x'range'value.left - x'range'value.right + 1;
end architecture;

entity lcs2016_99 is
  port ( x : in bit_vector(7 downto 0) := x"00";
         y : out bit_vector(3 downto 0);
         check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of lcs2016_99 is
  function low_end (v : bit_vector) return bit is
  begin
    if v'range'value.direction = ascending then
      return v(v'range'value.left);
    else
      return v(v'range'value.right);
    end if;
  end function;

  function count_ones (v : bit_vector) return natural is
    variable n : natural := 0;
  begin
    for i in v'range'value.right to v'range'value.left loop
      if v(i) = '1' then
        n := n + 1;
      end if;
    end loop;
    return n;
  end function;

  signal v : bit_vector(1 to 3);
  signal msb, lsb : bit;
  signal dir : range_direction;
  signal w : natural;
begin
  v <= x(2 downto 0);
  u: entity work.lcs2016_99_e generic map (HI => 6, LO => 3)
    port map (x => x(6 downto 3), msb => msb, lsb => lsb, dir => dir, w => w);

  y <= x(6 downto 3);
  check_1 <= natural'range'value = (0, natural'right, ascending)
             and natural'range'value.direction = ascending;
  check_2 <= v'range'value = (1, 3, ascending) and x'range'value = (7, 0, descending);
  check_3 <= msb = x(6) and lsb = x(3) and dir = descending and w = 4;
  check_4 <= low_end(x) = x(0) and low_end(v) = x(2);
  check_5 <= count_ones(x(7 downto 4)) = (bit'pos(x(7)) + bit'pos(x(6)) + bit'pos(x(5)) + bit'pos(x(4)));
end architecture;
