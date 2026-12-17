-- Oracle of vhdl_library_sv_top: top.sv written in VHDL, run under nvc.
-- nvc: --work=alu_lib alu.vhd --work=work wrap.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_library_sv_top_golden is
  port (a, b : in std_logic_vector(5 downto 0) := "000000";
        op   : in std_logic := '0';
        y    : out std_logic_vector(5 downto 0);
        check_1 : out boolean);
end entity;

architecture rtl of vhdl_library_sv_top_golden is
  signal y_s, sum : std_logic_vector(5 downto 0);
begin
  u : entity work.wrap generic map (W => 6) port map (a => a, b => b, op => op, y => y_s);
  y <= y_s;
  sum <= std_logic_vector(unsigned(a) + unsigned(b));
  check_1 <= y_s = (a xor b) when op = '1' else y_s = sum;
end architecture;
