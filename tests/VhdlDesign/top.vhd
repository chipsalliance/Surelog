-- Hierarchy: entity and component instances under for-, if- and
-- case-generate, generic maps folded per instance, a record signal,
-- an array signal and a combinational process(all) with a loop.
-- Every output depends on the inputs (a synthesis test): each counter
-- has its own enable, and the record, array and loop results are mixed
-- with the data input before they reach an output.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cfg_pkg.all;

entity top is
  generic (N : natural := 2; MODE : natural := 1);
  port (clk, rst : in  std_logic;
        en       : in  std_logic_vector(N - 1 downto 0);
        din      : in  byte_t;
        sel      : in  std_logic_vector(1 downto 0);
        o        : out std_logic_vector(8 * N - 1 downto 0);
        b        : out std_logic_vector(N - 1 downto 0);
        p        : out std_logic_vector(N - 1 downto 0);
        sum      : out byte_t;
        m        : out byte_t);
end entity;

architecture rtl of top is
  component counter is
    generic (WIDTH : natural := 8);
    port (clk, rst, en : in std_logic;
          q            : out std_logic_vector(WIDTH - 1 downto 0);
          busy, par    : out std_logic);
  end component;
  signal pair : pair_t;
  signal mem  : mem_t;
begin
  g : for i in 0 to N - 1 generate
    u : counter
      generic map (WIDTH => 8)
      port map (clk => clk, rst => rst, en => en(i),
                q => o(8 * i + 7 downto 8 * i), busy => b(i), par => p(i));
  end generate;

  gi : if MODE = 1 generate
    pair.lo <= o(7 downto 0) xor din;
  else generate
    pair.lo <= (others => '0');
  end generate;

  gc : case MODE generate
    when 0 =>
      pair.hi <= (others => '0');
    when others =>
      pair.hi <= din xor x"A5";
  end generate;

  comb : process(all)
    variable acc : integer;
  begin
    acc := 0;
    for k in 0 to DEPTH - 1 loop
      mem(k) <= std_logic_vector(rotate_left(unsigned(pair.lo), k));
      acc := inc(acc);
    end loop;
    -- acc is DEPTH after the loop.
    sum <= std_logic_vector(unsigned(pair.hi) + to_unsigned(acc, 8));
  end process;

  m <= mem(to_integer(unsigned(sel)));
end architecture;
