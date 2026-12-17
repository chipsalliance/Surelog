-- MixedLangCob sv_top_vhdl_case_generate: a VHDL entity whose body is a
-- VHDL-2008 CASE GENERATE (with alternative labels) and an IF GENERATE
-- with elsif / else, chosen by its generics.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sel_ent is
  generic (MODE : natural := 0; INV : boolean := false);
  port (a, b : in  std_logic_vector(7 downto 0);
        y    : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of sel_ent is
  signal t : std_logic_vector(7 downto 0);
begin
  g_mode : case MODE generate
    when g_add: 0 =>
      t <= std_logic_vector(unsigned(a) + unsigned(b));
    when g_xor: 1 =>
      t <= a xor b;
    when g_oth: others =>
      t <= a and b;
  end generate;

  g_inv : if i1: INV generate
    y <= not t;
  else i0: generate
    y <= t;
  end generate;
end architecture;
