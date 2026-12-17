-- MixedLangCob sv_top_vhdl_generics: a VHDL entity whose generics of four
-- kinds (integer, boolean, string, std_logic_vector) are set from a
-- SystemVerilog instance; each generic's value is observable on a port.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity gen_ent is
  generic (N : integer := 1;
           B : boolean := false;
           S : string := "ab";
           V : std_logic_vector(3 downto 0) := "0000");
  port (x     : in  std_logic_vector(7 downto 0);
        y     : out std_logic_vector(7 downto 0);
        b_o   : out std_logic;
        s_len : out std_logic_vector(7 downto 0);
        s_c   : out std_logic_vector(7 downto 0);
        v_o   : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of gen_ent is
begin
  y     <= std_logic_vector(unsigned(x) + N);
  b_o   <= '1' when B else '0';
  s_len <= std_logic_vector(to_unsigned(S'length, 8));
  s_c   <= std_logic_vector(to_unsigned(character'pos(S(S'left)), 8));
  v_o   <= V;
end architecture;
