-- MixedLangCob vhdl_top_sv_params: a VHDL top instantiating a
-- SystemVerilog module through a component twice, once overriding every
-- parameter (integer, bit from a std_logic '1', string, std_logic_vector)
-- and once with the defaults.  Each check_<n> port is TRUE for every
-- input value.
-- Oracle: golden.vhd, sv_gen written in VHDL, under the same top, run
-- under nvc (--std=2019) with every check TRUE and proven by yosys on
-- GHDL's synthesis of it.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_params is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y1, y2 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_params is
  component sv_gen is
    generic (N : integer := 1;
             B : std_logic := '0';
             S : string := "ab";
             V : std_logic_vector(3 downto 0) := "0000");
    port (x     : in  std_logic_vector(7 downto 0);
          y     : out std_logic_vector(7 downto 0);
          b_o   : out std_logic;
          s_len : out std_logic_vector(7 downto 0);
          s_c   : out std_logic_vector(7 downto 0);
          v_o   : out std_logic_vector(3 downto 0));
  end component;
  signal b1, b2 : std_logic;
  signal l1, c1, l2, c2, y1_s, y2_s, e1, e2 : std_logic_vector(7 downto 0);
  signal v1, v2 : std_logic_vector(3 downto 0);
begin
  u_set : sv_gen generic map (N => 5, B => '1', S => "xyz", V => "1010")
    port map (x => x, y => y1_s, b_o => b1, s_len => l1, s_c => c1, v_o => v1);
  u_def : sv_gen
    port map (x => x, y => y2_s, b_o => b2, s_len => l2, s_c => c2, v_o => v2);
  y1 <= y1_s;
  y2 <= y2_s;
  e1 <= std_logic_vector(unsigned(x) + 5);
  e2 <= std_logic_vector(unsigned(x) + 1);
  check_1 <= y1_s = e1 and y2_s = e2;
  check_2 <= b1 = '1' and b2 = '0';
  check_3 <= unsigned(l1) = 3 and unsigned(c1) = 120 and unsigned(l2) = 2 and unsigned(c2) = 97;
  check_4 <= v1 = "1010" and v2 = "0000";
end architecture;
