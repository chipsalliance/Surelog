-- Oracle of vhdl_gen_sv_instances: sv_mods.sv written in VHDL, under the
-- top of top.vhd, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_add_golden is
  generic (K : integer := 0);
  port (x : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of sv_add_golden is
begin
  y <= std_logic_vector(unsigned(x) + K);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_rot_golden is
  generic (K : integer := 0);
  port (x : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;
architecture rtl of sv_rot_golden is
begin
  y <= std_logic_vector(rotate_left(unsigned(x), K));
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_gen_sv_instances_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y0, y1, y2, y3 : out std_logic_vector(7 downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_gen_sv_instances_golden is
  type vec_t is array (0 to 3) of std_logic_vector(7 downto 0);
  signal y : vec_t;
  signal e0, e2 : std_logic_vector(7 downto 0);
begin
  g : for i in 0 to 3 generate
    ev : if i mod 2 = 0 generate
      u : entity work.sv_add_golden generic map (K => i + 1) port map (x => x, y => y(i));
    else od : generate
      u : entity work.sv_rot_golden generic map (K => i) port map (x => x, y => y(i));
    end generate;
  end generate;
  y0 <= y(0); y1 <= y(1); y2 <= y(2); y3 <= y(3);
  e0 <= std_logic_vector(unsigned(x) + 1);
  e2 <= std_logic_vector(unsigned(x) + 3);
  check_1 <= y(0) = e0 and y(2) = e2;
  check_2 <= y(1) = (x(6 downto 0) & x(7)) and y(3) = (x(4 downto 0) & x(7 downto 5));
end architecture;
