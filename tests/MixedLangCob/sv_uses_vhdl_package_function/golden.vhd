-- Oracle of sv_uses_vhdl_package_function: top.sv written in VHDL, run
-- under nvc.
-- nvc: util_pkg.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use work.util_pkg.all;

entity sv_uses_vhdl_package_function_golden is
  port (d : in std_logic_vector(W - 1 downto 0) := x"00";
        r : out std_logic_vector(W - 1 downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of sv_uses_vhdl_package_function_golden is
  signal r_s : std_logic_vector(W - 1 downto 0);
  -- $countones, written out
  function countones(x : std_logic_vector) return natural is
    variable n : natural := 0;
  begin
    for i in x'range loop
      if x(i) = '1' then n := n + 1; end if;
    end loop;
    return n;
  end function;
begin
  r_s <= rev(d);
  r <= r_s;
  check_1 <= r_s(0) = d(W - 1) and r_s(W - 1) = d(0) and rev(r_s) = d;
  check_2 <= ones(d) = countones(d) and ones(not d) = W - countones(d);
end architecture;
