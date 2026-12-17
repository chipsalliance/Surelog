-- MixedLangCob sv_top_vhdl_record_enum: a VHDL entity with a record port
-- and an enumeration port, both of types of pkt_pkg.
library ieee;
use ieee.std_logic_1164.all;
use work.pkt_pkg.all;

entity rec_ent is
  port (p   : in  pkt_t;
        st  : in  state_t;
        q   : out pkt_t;
        nst : out state_t);
end entity;

architecture rtl of rec_ent is
begin
  q.a <= not p.a;
  q.b <= p.b xor p.a(0);
  with st select nst <=
    RUN  when IDLE,
    DONE when RUN,
    IDLE when DONE;
end architecture;
