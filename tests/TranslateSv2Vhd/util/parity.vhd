-- TranslateSv2Vhd: a VHDL file, already in the target language, copied
-- byte for byte.
library ieee;
use ieee.std_logic_1164.all;

entity parity is
  port (d : in std_logic_vector(7 downto 0); p : out std_logic);
end entity;

architecture rtl of parity is
begin
  p <= xor d;
end architecture;
