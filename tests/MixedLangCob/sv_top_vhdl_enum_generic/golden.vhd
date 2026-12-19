-- Oracle of sv_top_vhdl_enum_generic: top.sv written in VHDL, run under nvc.
-- nvc: alu.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.op_pkg.all;

entity sv_top_vhdl_enum_generic_golden is
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        ys : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3, check_4, check_5 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_enum_generic_golden is
  signal y_add, y_sub, y_xor : std_logic_vector(7 downto 0);
  signal y_and : std_logic_vector(3 downto 0);
  signal c_add, c_sub, c_xor, c_and : natural range 0 to 3;
begin
  u_add : entity work.alu port map (a => a, b => b, y => y_add, code => c_add);
  u_sub : entity work.alu generic map (OP => op_sub)
    port map (a => a, b => b, y => y_sub, code => c_sub);
  u_xor : entity work.alu generic map (OP => op_xor, W => 8)
    port map (a => a, b => b, y => y_xor, code => c_xor);
  u_and : entity work.alu generic map (OP => op_and, W => 4)
    port map (a => a(3 downto 0), b => b(7 downto 4), y => y_and, code => c_and);
  ys <= y_sub;
  check_1 <= y_add = std_logic_vector(unsigned(a) + unsigned(b));
  check_2 <= y_sub = std_logic_vector(unsigned(a) - unsigned(b));
  check_3 <= y_xor = (a xor b);
  check_4 <= y_and = (a(3 downto 0) and b(7 downto 4));
  check_5 <= c_add = 0 and c_sub = 1 and c_xor = 2 and c_and = 3;
end architecture;
