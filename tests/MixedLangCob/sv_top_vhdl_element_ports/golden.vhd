-- Oracle of sv_top_vhdl_element_ports: top.sv written in VHDL, run under
-- nvc.
-- nvc: elt_sel.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
entity sv_top_vhdl_element_ports_golden is
  port (a : in std_logic_vector(7 downto 0) := x"00";
        i : in natural range 0 to 7 := 0;
        e_o : out std_logic;
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_element_ports_golden is
  signal e : std_logic;
  signal b : std_logic_vector(7 downto 0);
  signal c : std_logic_vector(0 to 7);
  function rev (v : std_logic_vector(7 downto 0)) return std_logic_vector is
    variable r : std_logic_vector(0 to 7);
  begin
    for k in 0 to 7 loop
      r(k) := v(k);
    end loop;
    return r;
  end function;
begin
  u : entity work.elt_sel port map (a => a, i => i, e => e, b => b, c => c);
  e_o <= e;
  check_1 <= e = a(i);
  check_2 <= b = not a;
  check_3 <= c(0) = a(0) and c(7) = a(7) and c = rev(a);
end architecture;
