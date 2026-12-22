-- Oracle of sv_top_vhdl_gensub_generate: top.sv written in VHDL, run under nvc.
-- nvc: lanes.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_gensub_generate_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        check_1, check_2 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_gensub_generate_golden is
  type y_arr is array (0 to 1) of std_logic_vector(39 downto 0);
  signal y : y_arr;
  function exp (x : std_logic_vector; i, base : natural) return std_logic_vector is
  begin
    return std_logic_vector(resize(unsigned(x) * (i + 1) + base + i, 10));
  end function;
begin
  g : for k in 0 to 1 generate
    u : entity work.lanes generic map (BASE => 100 * k) port map (x => x, y => y(k));
  end generate;
  check_1 <= y(0)(9 downto 0) = exp(x, 0, 0) and y(0)(19 downto 10) = exp(x, 1, 0)
             and y(0)(29 downto 20) = exp(x, 2, 0) and y(0)(39 downto 30) = exp(x, 3, 0);
  check_2 <= y(1)(9 downto 0) = exp(x, 0, 100) and y(1)(39 downto 30) = exp(x, 3, 100);
end architecture;
