-- A vector is of the length of the vector it is assigned to (LRM 10.5.2.2,
-- 10.6.2.1).  nvc 1.23.1 rejects the three marked lines ("length of value
-- ... does not match length of target ..."); the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  generic (N : natural := 4);
  port (i : in std_logic_vector(31 downto 0);
        o : out std_logic_vector(11 downto 0));
end entity;

architecture rtl of dut is
  signal s32 : std_logic_vector(31 downto 0);
  signal s12 : std_logic_vector(11 downto 0);
  signal sn  : std_logic_vector(N - 1 downto 0);
  signal u   : std_logic_vector(0 to 7);
  signal h   : std_logic_vector(31 downto 0);
  signal w   : std_logic_vector(11 downto 0);
  signal x   : std_logic_vector(0 to 7);
begin
  o <= i;                                                 -- error
  s32(11 downto 0) <= s32;                                -- error
  h(31 downto 20) <= i(11 downto 0);
  s12 <= i(11 downto 0);
  sn <= i(N - 1 downto 0);
  x(0 to 3) <= sn;
  g : for k in 0 to 2 generate
    w(k * 4 + 3 downto k * 4) <= sn;
  end generate;
  process (i)
    variable v : std_logic_vector(7 downto 0);
  begin
    v := i(7 downto 0);
    v := i(8 downto 0);                                   -- error
    u <= v;
  end process;
end architecture;
