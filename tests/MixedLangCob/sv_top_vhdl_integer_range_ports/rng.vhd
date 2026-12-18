-- MixedLangCob sv_top_vhdl_integer_range_ports: the VHDL entity, whose
-- ports are of narrow INTEGER RANGE subtypes.
entity rng is
  generic (K : integer range -4 to 3 := 1);
  port (a : in  integer range -8 to 7;
        b : in  natural range 0 to 15;
        s : out integer range -16 to 23;
        d : out integer range -23 to 15;
        m : out natural range 0 to 8);
end entity;

architecture rtl of rng is
begin
  s <= a + b + K;
  d <= a - b;
  m <= abs(a);
end architecture;
