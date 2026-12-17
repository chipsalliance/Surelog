-- Latin-1: été
library ieee;
use ieee.std_logic_1164.all;
entity latin1 is
  port (a : in std_logic; y : out std_logic);
end entity;
architecture rtl of latin1 is
  constant S : string := "é";
begin
  -- pragma translate_off
  assert false report "sim only" severity note;
  -- pragma translate_on
`if TOOL_TYPE = "SIMULATION" then
  y <= a;
`else
  y <= not a;
`end if
end architecture;
