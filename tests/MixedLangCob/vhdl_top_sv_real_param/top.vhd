-- MixedLangCob vhdl_top_sv_real_param: a VHDL top setting an SV module's
-- REAL parameter from VHDL real generics -- a literal, an expression of a
-- real constant, and the SV default -- and its int parameter.  Each
-- check_<n> output is TRUE for every input value.
-- Oracle: golden.vhd, the same top with sv_scale written in VHDL, run
-- under nvc (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_real_param is
  port (a  : in  std_logic_vector(7 downto 0);
        y1 : out std_logic_vector(11 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_real_param is
  component sv_scale is
    generic (GAIN : real := 1.0; W : integer := 8);
    port (a : in  std_logic_vector(W-1 downto 0);
          y : out std_logic_vector(W+3 downto 0));
  end component;
  constant HALF : real := 0.5;
  signal y1_i, y2, y3 : std_logic_vector(11 downto 0);
begin
  u1 : sv_scale generic map (GAIN => 2.5) port map (a => a, y => y1_i);
  u2 : sv_scale generic map (GAIN => HALF * 1.5, W => 8) port map (a => a, y => y2);
  u3 : sv_scale port map (a => a, y => y3);
  y1 <= y1_i;
  check_1 <= unsigned(y1_i) = unsigned(a) * to_unsigned(10, 4);
  check_2 <= unsigned(y2) = unsigned(a) * to_unsigned(3, 4);
  check_3 <= unsigned(y3) = unsigned(a) * to_unsigned(4, 4);
end architecture;
