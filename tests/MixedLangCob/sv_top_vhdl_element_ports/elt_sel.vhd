-- MixedLangCob sv_top_vhdl_element_ports: a VHDL-2019 entity whose ports
-- are declared from the ATTRIBUTES OF AN EARLIER PORT of the same list
-- (LCS-2016-018 with LCS-2016-086): `i : in a'index`, `e : out a'element`,
-- `b : out a'subtype` and `c : out std_logic_vector(a'reverse_range)`.
library ieee;
use ieee.std_logic_1164.all;

entity elt_sel is
  port (a : in std_logic_vector(7 downto 0);
        i : in a'index;
        e : out a'element;
        b : out a'subtype;
        c : out std_logic_vector(a'reverse_range));
end entity;

architecture rtl of elt_sel is
begin
  e <= a(i);
  b <= not a;
  -- c is ascending (0 to 7): c(0) is its leftmost bit, a(0)
  process (all) is
  begin
    for k in a'range loop
      c(k) <= a(k);
    end loop;
  end process;
end architecture;
