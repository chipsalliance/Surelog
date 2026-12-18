-- Oracle of vhdl_top_sv_expr_actuals: sv_mix.sv written in VHDL, run under
-- nvc with top.vhd (bound to the component below).
-- nvc: golden.vhd top.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_mix is
  port (a : in  std_logic_vector(3 downto 0);
        b : in  std_logic_vector(3 downto 0);
        c : in  std_logic;
        y : out std_logic_vector(7 downto 0);
        p : out std_logic);
end entity;

architecture rtl of sv_mix is
  signal s5 : unsigned(4 downto 0);
begin
  s5 <= resize(unsigned(a), 5) + unsigned(b);
  y <= std_logic_vector(shift_left(resize(s5, 8), 1)) when c = '1'
       else std_logic_vector(resize(s5(3 downto 0), 8));
  p <= xor a;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity vhdl_top_sv_expr_actuals_golden is
  port (x, n : in std_logic_vector(3 downto 0) := x"0";
        r : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_expr_actuals_golden is
  component vhdl_top_sv_expr_actuals is
    port (x, n : in std_logic_vector(3 downto 0);
          r : out std_logic_vector(7 downto 0);
          check_1, check_2, check_3 : out boolean);
  end component;
begin
  u : component vhdl_top_sv_expr_actuals port map (x, n, r, check_1, check_2, check_3);
end architecture;
