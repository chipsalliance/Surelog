-- Oracle of sv_top_vhdl_generic_package: top.sv written in VHDL, run under
-- nvc.
-- nvc: scaler.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_generic_package_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        y8 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_generic_package_golden is
  signal y8_i : std_logic_vector(7 downto 0);
  signal y6 : std_logic_vector(5 downto 0);
  signal y4 : std_logic_vector(3 downto 0);
  signal t8, t6 : boolean;
  function sat (a, b, lim : natural) return natural is
  begin
    if a + b > lim then
      return lim;
    end if;
    return a + b;
  end function;
  function n (v : std_logic_vector) return natural is
  begin
    return to_integer(unsigned(v));
  end function;
begin
  u8 : entity work.scaler port map (a => a, b => b, y => y8_i, top => t8);
  u6 : entity work.scaler generic map (W => 6, LIMIT => 50)
    port map (a => a(5 downto 0), b => b(5 downto 0), y => y6, top => t6);
  u4 : entity work.sat4_ent port map (a => a(3 downto 0), b => b(7 downto 4), y => y4);
  y8 <= y8_i;
  check_1 <= n(y8_i) = sat(n(a), n(b), 200) and t8 = (n(y8_i) = 200);
  check_2 <= n(y6) = sat(n(a(5 downto 0)), n(b(5 downto 0)), 50) and t6 = (n(y6) = 50);
  check_3 <= n(y4) = sat(n(a(3 downto 0)), n(b(7 downto 4)), 9);
  check_4 <= n(y8_i) <= 200 and n(y6) <= 50 and n(y4) <= 9;
end architecture;
