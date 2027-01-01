-- std_logic_unsigned's and std_logic_signed's relational operators of a
-- std_logic_vector and an INTEGER are UNSIGNED(L) op R, resp. SIGNED(L)
-- op R, of std_logic_arith, which compares the integer truncated to
-- L'length + 1, resp. L'length, bits (nvc: "0100" >= 16 is TRUE under
-- std_logic_unsigned, 16 reading "10000" = -16).
library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_unsigned.all;
entity cmp_u is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        ge, lt, eq, ek : out boolean);
end entity;
architecture rtl of cmp_u is
begin
  ge <= l4 >= ri;
  lt <= ri < l4;
  eq <= l4 = ri;
  ek <= l4 >= 16;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_signed.all;
entity cmp_s is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        gt, le, ne, ek : out boolean);
end entity;
architecture rtl of cmp_s is
begin
  gt <= l4 > ri;
  le <= ri <= l4;
  ne <= l4 /= ri;
  ek <= l4 = 20;
end architecture;

-- With numeric_std also visible, its UNSIGNED and SIGNED against an
-- INTEGER are numeric_std's comparisons of the values (no truncation);
-- the std_logic_vector still has the vendor package's.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.std_logic_unsigned.all;
entity cmp_nu is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        lt, ek, sv : out boolean);
end entity;
architecture rtl of cmp_nu is
  signal u4 : unsigned(3 downto 0);
begin
  u4 <= unsigned(l4);
  lt <= u4 < 20;
  ek <= u4 >= 16;
  sv <= l4 >= ri;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use ieee.std_logic_signed.all;
entity cmp_ns is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        gt, ek, sv : out boolean);
end entity;
architecture rtl of cmp_ns is
  signal s4 : signed(3 downto 0);
begin
  s4 <= signed(l4);
  gt <= s4 > ri;
  ek <= s4 = 20;
  sv <= l4 = 20;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
entity dut is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        y : out boolean_vector(13 downto 0));
end entity;
architecture rtl of dut is
begin
  u : entity work.cmp_u port map (ri, l4, y(0), y(1), y(2), y(3));
  s : entity work.cmp_s port map (ri, l4, y(4), y(5), y(6), y(7));
  nu : entity work.cmp_nu port map (ri, l4, y(8), y(9), y(10));
  ns : entity work.cmp_ns port map (ri, l4, y(11), y(12), y(13));
end architecture;
