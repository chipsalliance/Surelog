-- MixedLangCob vhdl_library_sv_top: a work entity instantiating the
-- library alu_lib's alu by a selected name (entity alu_lib.alu).
library ieee;
use ieee.std_logic_1164.all;
library alu_lib;

entity wrap is
  generic (W : positive := 8);
  port (a, b : in  std_logic_vector(W - 1 downto 0);
        op   : in  std_logic;
        y    : out std_logic_vector(W - 1 downto 0));
end entity;

architecture rtl of wrap is
begin
  u : entity alu_lib.alu generic map (W => W) port map (a => a, b => b, op => op, y => y);
end architecture;
