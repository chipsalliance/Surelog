-- Oracle of vhdl_top_sv_cond_generics: sv_scale written in VHDL and the
-- top of top.vhd instantiating it by entity, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_scale_golden is
  generic (W : integer := 4;
           K : integer := 0);
  port (a   : in  std_logic_vector(7 downto 0);
        y   : out std_logic_vector(W - 1 downto 0);
        w_o : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of sv_scale_golden is
begin
  y   <= std_logic_vector(resize(unsigned(a), W) + K);
  w_o <= std_logic_vector(to_unsigned(W, 8));
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_cond_generics_golden is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_cond_generics_golden is
  constant WIDE1 : boolean := true;
  constant WIDE2 : boolean := false;
  constant MODE : natural := 1;
  signal y1 : std_logic_vector(7 downto 0);
  signal y2, y3 : std_logic_vector(3 downto 0);
  signal w1, w2, w3 : std_logic_vector(7 downto 0);
  signal e1 : unsigned(7 downto 0);
  signal e2, e3 : unsigned(3 downto 0);
begin
  u1 : entity work.sv_scale_golden
    generic map (W => 8 when WIDE1 else 4,
                 K => 3 when WIDE1 else 5 when MODE = 1 else 7)
    port map (a => x when WIDE1 else not x, y => y1, w_o => w1);
  u2 : entity work.sv_scale_golden
    generic map (W => 8 when WIDE2 else 4,
                 K => 3 when WIDE2 else 5 when MODE = 1 else 7)
    port map (a => x when WIDE2 else not x, y => y2, w_o => w2);
  u3 : entity work.sv_scale_golden
    generic map (W => 8 when WIDE2 else 4,
                 K => 3 when WIDE2 else 5 when MODE = 2 else 7)
    port map (a => x, y => y3, w_o => w3);
  e1 <= unsigned(x) + 3;
  e2 <= resize(unsigned(not x), 4) + 5;
  e3 <= resize(unsigned(x), 4) + 7;
  check_1 <= unsigned(y1) = e1 and unsigned(w1) = 8;
  check_2 <= unsigned(y2) = e2 and unsigned(w2) = 4;
  check_3 <= unsigned(y3) = e3 and unsigned(w3) = 4;
end architecture;
