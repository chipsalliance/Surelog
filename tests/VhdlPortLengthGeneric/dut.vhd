-- An actual is of the length of its port, whose width is a generic of
-- the entity instantiated (LRM 6.5.7.1).  nvc 1.23.1 rejects the marked
-- lines when it elaborates them ("actual length 7 does not match formal
-- length 8"); the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity sub is
  generic (width : natural := 4);
  port (p : in std_logic_vector (width - 1 downto 0);
        o : out std_logic);
end entity;

architecture rtl of sub is
begin
  o <= p(0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (a : in std_logic_vector (6 downto 0);
        b : in std_logic_vector (3 downto 0);
        o1, o2, o3, o4, o5 : out std_logic);
end entity;

architecture rtl of dut is
begin
  i1: entity work.sub
    generic map (width => 8)
    port map (p => a, o => o1);                                -- error
  i2: entity work.sub
    port map (p => a, o => o2);                                -- error
  i3: entity work.sub
    generic map (width => 7)
    port map (p => a, o => o3);
  i4: entity work.sub
    port map (p => b, o => o4);
  i5: entity work.sub
    generic map (width => 8)
    port map (p => '0' & a, o => o5);
end architecture;
