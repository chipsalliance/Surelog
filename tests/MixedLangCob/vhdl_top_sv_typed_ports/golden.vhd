-- Oracle of vhdl_top_sv_typed_ports: sv_calc.sv written in VHDL under the
-- top of top.vhd, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_calc is
  generic (OFS : integer := 5; NEG : bit := '0');
  port (a : in integer; f : in bit; b : in bit_vector(7 downto 0);
        s : out integer; z : out bit; lo : out bit_vector(7 downto 0));
end entity;

architecture rtl of sv_calc is
begin
  s  <= -(a + OFS) when NEG = '1' else a + OFS;
  z  <= not f when b = x"00" else f;
  lo <= to_bitvector(std_logic_vector(to_signed(a, 8))) xor b;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_typed_ports_golden is
  port (a : in integer range -100000 to 100000 := 0;
        f : in bit := '0';
        b : in bit_vector(7 downto 0) := x"00";
        s1, s2 : out integer;
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_typed_ports_golden is
  component sv_calc is
    generic (OFS : integer := 5; NEG : bit := '0');
    port (a : in integer; f : in bit; b : in bit_vector(7 downto 0);
          s : out integer; z : out bit; lo : out bit_vector(7 downto 0));
  end component;
  signal r1, r2 : integer;
  signal z1, z2 : bit;
  signal l1, l2 : bit_vector(7 downto 0);
  signal e : bit_vector(7 downto 0);
  signal ez : bit;
begin
  u1 : sv_calc port map (a, f, b, r1, z1, l1);
  u2 : sv_calc generic map (OFS => -9, NEG => '1')
               port map (a => a, f => f, b => b, s => r2, z => z2, lo => l2);
  s1 <= r1;
  s2 <= r2;
  e <= to_bitvector(std_logic_vector(to_signed(a, 8))) xor b;
  check_1 <= r1 = a + 5 and r2 = -(a - 9);
  ez <= not f when b = x"00" else f;
  check_2 <= z1 = ez and z2 = ez;
  check_3 <= l1 = e and l2 = e;
end architecture;
