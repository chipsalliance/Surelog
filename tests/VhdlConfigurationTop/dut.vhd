-- #4931: a configuration declaration binds where it is the top.  -top
-- csac elaborates ADDER(CSA) with its two ADDER components bound to
-- ADDER(RCA), as nvc 1.23.1's `-e csac` does (F & COUT = A + B + CIN on
-- every vector).  GHDL's gna/issue123.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity adder is
  generic (width : positive := 8);
  port (cin  : in  std_logic;
        a, b : in  std_logic_vector(width - 1 downto 0);
        f    : out std_logic_vector(width - 1 downto 0);
        cout : out std_logic);
end entity;

architecture rca of adder is
  signal cin0 : unsigned(0 downto 0);
  signal fin  : unsigned(width downto 0);
begin
  cin0(0) <= cin;
  fin  <= resize(unsigned(a), width + 1) + resize(unsigned(b), width + 1) + cin0;
  f    <= std_logic_vector(fin(width - 1 downto 0));
  cout <= fin(width);
end architecture;

architecture csa of adder is
  component adder is
    generic (width : positive);
    port (cin  : in  std_logic;
          a, b : in  std_logic_vector(width - 1 downto 0);
          f    : out std_logic_vector(width - 1 downto 0);
          cout : out std_logic);
  end component;
  signal f0, f1       : std_logic_vector(width - 1 downto 0);
  signal cout0, cout1 : std_logic;
begin
  add0 : adder generic map (width => width)
    port map (cin => '0', a => a, b => b, f => f0, cout => cout0);
  add1 : adder generic map (width => width)
    port map (cin => '1', a => a, b => b, f => f1, cout => cout1);
  cout <= cout1 when cin = '1' else cout0;
  f    <= f1    when cin = '1' else f0;
end architecture;

configuration csac of adder is
  for csa
    for all : adder
      use entity work.adder(rca);
    end for;
  end for;
end configuration;
