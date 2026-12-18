-- MixedLangCob sv_top_vhdl_interface_refs: the VHDL-2019 entity, whose
-- interface declarations refer to earlier ones of the same list.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity refs is
  generic (W    : positive;
           W2   : positive := 2 * W;
           INIT : std_logic_vector(W - 1 downto 0) := (others => '1');
           K    : W'subtype := 1;);
  port (a : in  std_logic_vector(W - 1 downto 0);
        b : in  std_logic_vector(a'range);
        c : in  a'subtype;
        y : out std_logic_vector(W2 - 1 downto 0);
        z : out std_logic_vector(a'range););
end entity;

architecture rtl of refs is
begin
  y <= std_logic_vector(resize(unsigned(a) * unsigned(b), W2) + K);
  z <= (a xor c) and INIT;
end architecture;
