-- MixedLangCob sv_top_vhdl_integer64_ports: the VHDL side, an entity whose
-- integer generic and integer ports need more than 32 bits (VHDL-2019
-- INTEGER spans 64 bits).
entity wide_add is
  generic (G : integer := 0);
  port (a : in  integer range 0 to 2**40 - 1;
        y : out integer;
        h : out integer range 0 to 2**30);
end entity;

architecture rtl of wide_add is
begin
  y <= a + G;
  h <= a / 2**10;
end architecture;
