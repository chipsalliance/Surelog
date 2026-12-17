-- Oracle of vhdl_top_sv_vhdl_pkg_ports: sv_alu.sv written in VHDL (as
-- the entity sv_alu), with top.vhd's architecture, run under nvc.
-- nvc: op_pkg.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.op_pkg.all;
entity sv_alu is
  port (op : in op_t; p : in pair_t; y : out std_logic_vector(7 downto 0); op_o : out op_t);
end entity;
architecture rtl of sv_alu is
begin
  with op select y <=
    std_logic_vector(unsigned(p.a) + unsigned(p.b)) when OP_ADD,
    std_logic_vector(unsigned(p.a) - unsigned(p.b)) when OP_SUB,
    p.a and p.b when OP_AND,
    p.a xor p.b when OP_XOR;
  op_o <= op;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.op_pkg.all;
entity vhdl_top_sv_vhdl_pkg_ports_golden is
  port (sel : in natural range 0 to 3 := 0;
        a, b : in std_logic_vector(7 downto 0) := x"00";
        y : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_vhdl_pkg_ports_golden is
  signal op, op_back : op_t;
  signal p : pair_t;
  signal y_s, e : std_logic_vector(7 downto 0);
begin
  op <= op_t'val(sel);
  p <= (a => a, b => b);
  u : entity work.sv_alu port map (op => op, p => p, y => y_s, op_o => op_back);
  y <= y_s;
  with op select e <=
    std_logic_vector(unsigned(a) + unsigned(b)) when OP_ADD,
    std_logic_vector(unsigned(a) - unsigned(b)) when OP_SUB,
    a and b when OP_AND,
    a xor b when OP_XOR;
  check_1 <= y_s = e and op_back = op;
end architecture;
