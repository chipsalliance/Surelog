-- Oracle of sv_gen_vhdl_instances: top.sv written in VHDL, run under nvc.
-- nvc: add_k.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_gen_vhdl_instances_golden is
  generic (SEL : integer := 1);
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y0, y1, y2, y3, z : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_gen_vhdl_instances_golden is
  type vec_t is array (0 to 3) of std_logic_vector(7 downto 0);
  signal y : vec_t;
  signal z_s, e0, e2 : std_logic_vector(7 downto 0);
begin
  g : for i in 0 to 3 generate
    ev : if i mod 2 = 0 generate
      u : entity work.add_k generic map (K => i + 1) port map (x => x, y => y(i));
    else od : generate
      u : entity work.xor_k generic map (K => i) port map (x => x, y => y(i));
    end generate;
  end generate;
  c : case SEL generate
    when c0 : 0 => u : entity work.add_k generic map (K => 10) port map (x => x, y => z_s);
    when cd : others => u : entity work.xor_k generic map (K => 7) port map (x => x, y => z_s);
  end generate;
  y0 <= y(0); y1 <= y(1); y2 <= y(2); y3 <= y(3); z <= z_s;
  e0 <= std_logic_vector(unsigned(x) + 1);
  e2 <= std_logic_vector(unsigned(x) + 3);
  check_1 <= y(0) = e0 and y(2) = e2;
  check_2 <= y(1) = (x xor x"02") and y(3) = (x xor x"08");
  check_3 <= z_s = (x xor x"80");
end architecture;
