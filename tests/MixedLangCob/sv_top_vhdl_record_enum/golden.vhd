-- Oracle of sv_top_vhdl_record_enum: top.sv written in VHDL, run under nvc.
-- nvc: pkt_pkg.vhd rec_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use work.pkt_pkg.all;

entity sv_top_vhdl_record_enum_golden is
  port (a : in std_logic_vector(3 downto 0) := "0000";
        b : in std_logic := '0';
        s : in std_logic_vector(1 downto 0) := "00";
        qa : out std_logic_vector(3 downto 0);
        qb : out std_logic;
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_record_enum_golden is
  signal p, q : pkt_t;
  signal st, nst : state_t;
begin
  p.a <= a;
  p.b <= b;
  st <= RUN when s = "01" else DONE when s = "10" else IDLE;
  u : entity work.rec_ent port map (p => p, st => st, q => q, nst => nst);
  qa <= q.a;
  qb <= q.b;
  check_1 <= q.a = not a;
  check_2 <= q.b = (b xor a(0));
  check_3 <= nst = RUN when st = IDLE else nst = DONE when st = RUN else nst = IDLE;
end architecture;
