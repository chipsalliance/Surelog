-- MixedLangCob sv_gen_vhdl_instances: two VHDL entities instantiated from
-- SystemVerilog generate constructs, their generic set from the genvar.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity add_k is
  generic (K : natural := 0);
  port (x : in  std_logic_vector(7 downto 0);
        y : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of add_k is
begin
  y <= std_logic_vector(unsigned(x) + K);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity xor_k is
  generic (K : natural := 0);
  port (x : in  std_logic_vector(7 downto 0);
        y : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of xor_k is
  constant M : std_logic_vector(7 downto 0) :=
    std_logic_vector(shift_left(to_unsigned(1, 8), K mod 8));
begin
  y <= x xor M;
end architecture;
