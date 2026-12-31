-- A positional aggregate gives each element of its index range exactly
-- once (LRM 9.3.3.3).  nvc 1.23.1 rejects each of the three marked lines
-- ("missing choice for element ..."); the rest is legal.
-- A length of a generic is checked when elaborating: sub is instantiated
-- with W => 2, its default 4 notwithstanding.
library ieee;
use ieee.std_logic_1164.all;

entity sub is
  generic (W : natural := 4);
  port (y : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of sub is
  signal x : std_logic_vector(W - 1 downto 0) := ('0', '1');
begin
  y <= x;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity dut is
  generic (N : natural := 3);
  port (o : out std_logic_vector(2 downto 0);
        p : out std_logic_vector(4 downto 0);
        q : out std_logic_vector(2 downto 0);
        u : out std_logic_vector);
end entity;

architecture a of dut is
  type arr_t is array (0 to 2) of std_logic;
  type str_arr is array (0 to 1) of string(1 to 2);
  constant bad : arr_t := ('0', '1');                     -- error
  constant c1 : arr_t := ('0', '1', '0');
  constant c2 : std_logic_vector(3 downto 0) := ("01", '1', '0');
  constant c3 : std_logic_vector(3 downto 0) := ('0', others => '1');
  constant c4 : str_arr := ("ab", "cd");
  constant c5 : std_logic_vector(N - 1 downto 0) := ('1', '0', '1');
  signal s2 : std_logic_vector(1 downto 0);
begin
  o <= ('1', '0');                                        -- error
  p <= ("01", '0');                                       -- error
  q <= ('1', '0', '1');
  u <= ('1', '0');
  process (s2) is
    variable v : std_logic_vector(3 downto 0);
  begin
    v := (s2, '0', '1');
  end process;
  i0 : entity work.sub generic map (W => 2) port map (y => o(1 downto 0));
end architecture;
