-- Oracle of vhdl_top_sv_component_config: sv_arith.sv written in VHDL,
-- run under nvc with top.vhd.
-- nvc: golden.vhd top.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_add is
  generic (W : integer := 4; K : integer := 0);
  port (x, y : in  std_logic_vector(W-1 downto 0);
        s    : out std_logic_vector(W-1 downto 0));
end entity;
architecture rtl of sv_add is
begin
  s <= std_logic_vector(unsigned(x) + unsigned(y) + K);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_sub is
  generic (W : integer := 4);
  port (x, y : in  std_logic_vector(W-1 downto 0);
        d    : out std_logic_vector(W-1 downto 0));
end entity;
architecture rtl of sv_sub is
begin
  d <= std_logic_vector(unsigned(x) - unsigned(y));
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity vhdl_top_sv_component_config_golden is
  port (a, b : in  std_logic_vector(7 downto 0) := x"00";
        s1   : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_component_config_golden is
  component vhdl_top_sv_component_config is
    port (a, b : in  std_logic_vector(7 downto 0);
          s1   : out std_logic_vector(7 downto 0);
          check_1, check_2, check_3 : out boolean);
  end component;
begin
  u : component vhdl_top_sv_component_config
    port map (a, b, s1, check_1, check_2, check_3);
end architecture;
