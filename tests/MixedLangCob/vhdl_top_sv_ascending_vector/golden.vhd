-- Oracle of vhdl_top_sv_ascending_vector: sv_swap.sv written in VHDL, run
-- under nvc with top.vhd (bound to the component below).
-- nvc: golden.vhd top.vhd
library ieee;
use ieee.std_logic_1164.all;

entity sv_swap is
  port (a   : in  std_logic_vector(7 downto 0);
        y   : out std_logic_vector(7 downto 0);
        msb : out std_logic;
        lsb : out std_logic);
end entity;

architecture rtl of sv_swap is
begin
  y   <= a(3 downto 0) & a(7 downto 4);
  msb <= a(7);
  lsb <= a(0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity vhdl_top_sv_ascending_vector_golden is
  port (a : in  std_logic_vector(0 to 7) := x"00";
        y : out std_logic_vector(0 to 7);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_ascending_vector_golden is
  component vhdl_top_sv_ascending_vector is
    port (a : in  std_logic_vector(0 to 7);
          y : out std_logic_vector(0 to 7);
          check_1, check_2, check_3, check_4 : out boolean);
  end component;
begin
  u : component vhdl_top_sv_ascending_vector
    port map (a, y, check_1, check_2, check_3, check_4);
end architecture;
