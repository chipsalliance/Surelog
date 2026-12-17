-- MixedLangCob sv_top_vhdl_lib_map: an entity mapped to the library mylib
-- by lib.map (Surelog -map), not analyzed into work.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sat is
  generic (W : positive := 8; LIM : natural := 200);
  port (a, b : in  unsigned(W - 1 downto 0);
        y    : out unsigned(W - 1 downto 0));
end entity;

architecture rtl of sat is
  signal s : unsigned(W downto 0);
begin
  s <= resize(a, W + 1) + resize(b, W + 1);
  y <= to_unsigned(LIM, W) when s > LIM else s(W - 1 downto 0);
end architecture;
