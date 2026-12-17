-- Oracle of sv_top_vhdl_nested_record: top.sv written in VHDL, run under
-- nvc.
-- nvc: hdr_pkg.vhd hdr_ent.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use work.hdr_pkg.all;

entity sv_top_vhdl_nested_record_golden is
  port (kind     : in std_logic_vector(1 downto 0) := "00";
        ahi, alo : in std_logic_vector(3 downto 0) := x"0";
        d0, d1   : in std_logic_vector(7 downto 0) := x"00";
        r0       : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_nested_record_golden is
  signal h, r : hdr_t;
begin
  h.kind    <= kind;
  h.addr.hi <= ahi;
  h.addr.lo <= alo;
  h.data(0) <= d0;
  h.data(1) <= d1;
  u : entity work.hdr_ent port map (h => h, r => r);
  r0 <= r.data(0);
  check_1 <= r.kind = not kind;
  check_2 <= r.addr.hi = alo and r.addr.lo = ahi;
  check_3 <= r.data(1) = d0 and r.data(0) = (d1 xor (ahi & alo));
end architecture;
