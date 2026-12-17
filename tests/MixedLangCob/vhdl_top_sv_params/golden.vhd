-- Oracle of vhdl_top_sv_params: sv_gen written in VHDL and the top of
-- top.vhd instantiating it by entity, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_gen_golden is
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
end entity;

architecture rtl of sv_gen_golden is
begin
  y     <= std_logic_vector(unsigned(x) + N);
  b_o   <= B;
  s_len <= std_logic_vector(to_unsigned(S'length, 8));
  s_c   <= std_logic_vector(to_unsigned(character'pos(S(S'left)), 8));
  v_o   <= V;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_params_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y1, y2 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_params_golden is
  signal b1, b2 : std_logic;
  signal l1, c1, l2, c2, y1_s, y2_s, e1, e2 : std_logic_vector(7 downto 0);
  signal v1, v2 : std_logic_vector(3 downto 0);
begin
  u_set : entity work.sv_gen_golden generic map (N => 5, B => '1', S => "xyz", V => "1010")
    port map (x => x, y => y1_s, b_o => b1, s_len => l1, s_c => c1, v_o => v1);
  u_def : entity work.sv_gen_golden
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
