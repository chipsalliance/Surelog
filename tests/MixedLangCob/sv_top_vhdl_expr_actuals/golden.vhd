-- Oracle of sv_top_vhdl_expr_actuals: top.sv written in VHDL, run under
-- nvc.
-- nvc: mix4.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_expr_actuals_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        n : in std_logic_vector(3 downto 0) := x"0";
        w : out std_logic_vector(15 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_expr_actuals_golden is
  signal z1, z2, z1s, bb : std_logic_vector(3 downto 0);
  signal w_i : std_logic_vector(15 downto 0);
  signal a1 : std_logic_vector(7 downto 0);
begin
  u1 : entity work.mix4 port map (a => n & x(7 downto 4), b => x(3 downto 0) xor n,
                                  s => and n, y => w_i(15 downto 8), z => z1s);
  z1 <= z1s(1 downto 0) & z1s(3 downto 2);
  u2 : entity work.mix4 port map (a => n & n, b => "0101", s => '1',
                                  y => w_i(7 downto 0), z => z2);
  w <= w_i;
  bb <= x(3 downto 0) xor n;
  a1 <= n & x(7 downto 4);
  check_1 <= w_i(15 downto 8) = (a1 xor (bb & bb)) when (and n) = '1' else w_i(15 downto 8) = a1;
  check_2 <= z1(1 downto 0) & z1(3 downto 2) = std_logic_vector(unsigned(bb) + 1);
  check_3 <= w_i(7 downto 0) = ((n & n) xor x"55");
  check_4 <= z2 = "0110";
end architecture;
