-- MixedLangCob sv_top_vhdl_wide_integer: a VHDL entity relying on the
-- VHDL-2019 64-BIT INTEGER (LCS-2016-026): an integer generic of 2**36, a
-- 40-bit `integer range 0 to 2**40 - 1` input port and an `integer` output
-- that holds values beyond 32 bits.
entity wide is
  generic (G : integer := 2**36);
  port (x  : in  integer range 0 to 2**40 - 1;
        s  : out integer;
        hi : out integer range 0 to 255);
end entity;

architecture rtl of wide is
begin
  s  <= x + G;
  hi <= x / 2**32;
end architecture;
