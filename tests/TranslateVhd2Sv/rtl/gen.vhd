-- TranslateVhd2Sv: a unit the translator refuses by name (a generate
-- statement); it is not written, and the rest of the design is.
library ieee;
use ieee.std_logic_1164.all;

entity rev is
  port (a : in  std_logic_vector(3 downto 0);
        y : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of rev is
begin
  g : for i in 0 to 3 generate
    y(i) <= a(3 - i);
  end generate;
end architecture;
