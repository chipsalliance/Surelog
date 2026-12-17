-- MixedLangCob sv_top_vhdl_nested_record: a VHDL entity reading and
-- writing the nested record of hdr_pkg field by field.
library ieee;
use ieee.std_logic_1164.all;
use work.hdr_pkg.all;

entity hdr_ent is
  port (h : in  hdr_t;
        r : out hdr_t);
end entity;

architecture rtl of hdr_ent is
begin
  r.kind    <= not h.kind;
  r.addr.hi <= h.addr.lo;
  r.addr.lo <= h.addr.hi;
  r.data(1) <= h.data(0);
  r.data(0) <= h.data(1) xor (h.addr.hi & h.addr.lo);
end architecture;
