-- Oracle of sv_top_vhdl_cond_actuals: top.sv written in VHDL, run under
-- nvc.
-- nvc: cond_wrap.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
entity sv_top_vhdl_cond_actuals_golden is
  generic (M1 : integer := 1);
  port (a, b : in std_logic_vector(7 downto 0) := x"00";
        p : in std_logic_vector(3 downto 0) := x"0";
        sel : in std_logic := '0';
        y0_o : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of sv_top_vhdl_cond_actuals_golden is
  signal y0, y1 : std_logic_vector(7 downto 0);
  signal w0, w1, k0, k1 : std_logic_vector(3 downto 0);
begin
  u0 : entity work.cond_wrap port map (a, b, p, sel, y0, w0, k0);
  u1 : entity work.cond_wrap generic map (MODE => M1) port map (a, b, p, sel, y1, w1, k1);
  y0_o <= y0;
  check_1 <= y0 = a(6 downto 0) & a(7) and y1 = b(6 downto 0) & b(7);
  check_2 <= ((sel = '1' and w0 = not p) or (sel = '0' and w0 = p)) and w1 = w0;
  check_3 <= k0 = "0101" and k1 = "1010";
end architecture;
