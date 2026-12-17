-- MixedLangCob vhdl_library_sv_top: an entity analyzed into the library
-- alu_lib (Surelog --work=alu_lib), not into work.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity alu is
  generic (W : positive := 8);
  port (a, b : in  std_logic_vector(W - 1 downto 0);
        op   : in  std_logic;
        y    : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of alu is
begin
  y <= std_logic_vector(unsigned(a) + unsigned(b)) when op = '0' else
       a xor b;
end architecture;
