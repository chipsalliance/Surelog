-- MixedLangCob vhdl_top_sv_paramod_reuse: a VHDL top instantiating one
-- SystemVerilog module five times with different parameter sets -- two
-- of them identical, two of different widths, one whose shift amount
-- wraps (SH = 11 at W = 8) -- including inside a for generate.  Each
-- check_<n> port is TRUE for every input value.
-- Oracle: golden.vhd, sv_shift written in VHDL, run under nvc
-- (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_paramod_reuse is
  port (d8  : in  std_logic_vector(7 downto 0) := x"00";
        d12 : in  std_logic_vector(11 downto 0) := x"000";
        r1, r2, r3 : out std_logic_vector(7 downto 0);
        r4  : out std_logic_vector(11 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_paramod_reuse is
  component sv_shift is
    generic (W : integer := 8; SH : integer := 1);
    port (d : in std_logic_vector(W - 1 downto 0);
          rl, sr : out std_logic_vector(W - 1 downto 0));
  end component;
  type v8_arr is array (0 to 1) of std_logic_vector(7 downto 0);
  signal ga, gs : v8_arr;
  signal a1, s1, a3, s3 : std_logic_vector(7 downto 0);
  signal a4, s4 : std_logic_vector(11 downto 0);
begin
  u1 : sv_shift generic map (W => 8, SH => 3) port map (d => d8, rl => a1, sr => s1);
  g : for i in 0 to 1 generate
    u : sv_shift generic map (W => 8, SH => 3) port map (d => d8, rl => ga(i), sr => gs(i));
  end generate;
  u3 : sv_shift generic map (W => 8, SH => 11) port map (d => d8, rl => a3, sr => s3);
  u4 : sv_shift generic map (W => 12, SH => 5) port map (d => d12, rl => a4, sr => s4);
  r1 <= a1; r2 <= ga(1); r3 <= a3; r4 <= a4;

  check_1 <= a1 = std_logic_vector(rotate_left(unsigned(d8), 3))
             and s1 = std_logic_vector(shift_right(unsigned(d8), 3))
             and ga(0) = a1 and ga(1) = a1 and gs(1) = s1;
  check_2 <= a3 = a1 and s3 = s1;
  check_3 <= a4 = std_logic_vector(rotate_left(unsigned(d12), 5))
             and s4 = std_logic_vector(shift_right(unsigned(d12), 5));
end architecture;
