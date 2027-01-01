-- An actual is of the length of its port (LRM 6.5.7.1).  nvc 1.23.1
-- rejects the marked lines ("length of value 7 does not match length of
-- target 8"); the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity sub is
  port (p : in std_logic_vector (7 downto 0);
        o : out std_logic);
end entity;

architecture rtl of sub is
begin
  o <= p(0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity gsub is
  generic (W : natural := 8);
  port (p : in std_logic_vector (W - 1 downto 0);
        o : out std_logic);
end entity;

architecture rtl of gsub is
begin
  o <= p(0);
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (a : in std_logic_vector (6 downto 0);
        b : in std_logic_vector (15 downto 0);
        o1, o2, o3, o4, o5, o6, o7 : out std_logic);
end entity;

architecture rtl of dut is
  component sub is
    port (p : in std_logic_vector (7 downto 0);
          o : out std_logic);
  end component;
  signal s8 : std_logic_vector (7 downto 0);
begin
  s8 <= b(7 downto 0);
  i1: entity work.sub port map (p => a, o => o1);             -- error
  i2: sub port map (a, o2);                                   -- error
  i3: entity work.sub port map (p => b(12 downto 0), o => o3); -- error
  i4: entity work.sub port map (p => s8, o => o4);
  i5: entity work.sub port map (p => b(15 downto 8), o => o5);
  i6: entity work.gsub generic map (W => 7) port map (p => a, o => o6);
  i7: entity work.sub port map (p => '0' & a, o => o7);
end architecture;
