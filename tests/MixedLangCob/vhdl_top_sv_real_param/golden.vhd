-- Oracle of vhdl_top_sv_real_param: sv_scale.sv written in VHDL, run
-- under nvc with top.vhd (bound to the component below).
-- nvc: golden.vhd top.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_scale is
  generic (GAIN : real := 1.0; W : integer := 8);
  port (a : in  std_logic_vector(W-1 downto 0);
        y : out std_logic_vector(W+3 downto 0));
end entity;

architecture rtl of sv_scale is
  constant G : integer := integer(GAIN * 4.0);
begin
  y <= std_logic_vector(resize(unsigned(a) * to_unsigned(G, 4), W + 4));
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity vhdl_top_sv_real_param_golden is
  port (a  : in  std_logic_vector(7 downto 0) := x"00";
        y1 : out std_logic_vector(11 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_real_param_golden is
  component vhdl_top_sv_real_param is
    port (a  : in  std_logic_vector(7 downto 0);
          y1 : out std_logic_vector(11 downto 0);
          check_1, check_2, check_3 : out boolean);
  end component;
begin
  u : component vhdl_top_sv_real_param port map (a, y1, check_1, check_2, check_3);
end architecture;
