-- TranslateVhd2Sv: a unit in another directory, instantiated with a
-- generic map; its translation mirrors the directory.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity leaf is
  generic (W : positive := 4; K : natural := 1);
  port (a : in  std_logic_vector(W - 1 downto 0);
        y : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of leaf is
begin
  y <= std_logic_vector(unsigned(a) + K);
end architecture;
