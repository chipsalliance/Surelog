-- MixedLangCob sv_top_vhdl_positional: a VHDL entity with three generics
-- (the last one defaulted) and four ports.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity mac is
  generic (W : positive := 8; K : natural := 1; NEG : boolean := false);
  port (a, b : in  std_logic_vector(W - 1 downto 0);
        c    : in  std_logic_vector(W - 1 downto 0);
        y    : out std_logic_vector(W - 1 downto 0));
end entity;
architecture rtl of mac is
  signal p : unsigned(2 * W - 1 downto 0);
  signal r : unsigned(W - 1 downto 0);
begin
  p <= unsigned(a) * unsigned(b);
  r <= p(W - 1 downto 0) + unsigned(c) + K;
  y <= std_logic_vector(0 - r) when NEG else std_logic_vector(r);
end architecture;
