-- UTF-8 é
library ieee;
use ieee.std_logic_1164.all;
entity utf8_bom is
  port (a : in std_logic; \y é\ : out std_logic);
end entity;
architecture rtl of utf8_bom is begin
  \y é\ <= a; -- €
end architecture;