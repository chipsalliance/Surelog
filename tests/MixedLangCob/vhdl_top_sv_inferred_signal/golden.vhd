-- Oracle of vhdl_top_sv_inferred_signal: sv_mix written in VHDL and the
-- top of top.vhd instantiating it by entity, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_mix_golden is
  generic (W : integer := 4);
  port (a   : in  std_logic_vector(W - 1 downto 0);
        b   : in  std_logic_vector(W - 1 downto 0);
        y   : out std_logic_vector(W - 1 downto 0);
        w_o : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of sv_mix_golden is
begin
  g : for i in 0 to W - 1 generate
    y(i) <= a(W - 1 - i) xor b(i);
  end generate;
  w_o <= std_logic_vector(to_unsigned(W, 8));
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_inferred_signal_golden is
  port (x : in std_logic_vector(9 downto 0) := "0000000000";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_inferred_signal_golden is
  signal a : std_logic_vector := "1010010101";
  signal a2 : std_logic_vector := 10x"2A5";
  signal b : std_logic_vector := (5 downto 0 => '0');
  signal ya : std_logic_vector(9 downto 0);
  signal yb : std_logic_vector(5 downto 0);
  signal wa, wb : std_logic_vector(7 downto 0);

  function rev_xor (p, q : std_logic_vector) return std_logic_vector is
    variable r : std_logic_vector(p'length - 1 downto 0);
    alias pa : std_logic_vector(p'length - 1 downto 0) is p;
    alias qa : std_logic_vector(q'length - 1 downto 0) is q;
  begin
    for i in 0 to p'length - 1 loop
      r(i) := pa(p'length - 1 - i) xor qa(i);
    end loop;
    return r;
  end function;
begin
  a <= x;
  a2 <= not x;
  b <= x(9 downto 4);
  u1 : entity work.sv_mix_golden generic map (W => a'length)
    port map (a => a, b => a2, y => ya, w_o => wa);
  u2 : entity work.sv_mix_golden generic map (W => b'length)
    port map (a => b, b => x(5 downto 0), y => yb, w_o => wb);
  check_1 <= a'length = 10 and a2'length = 10 and b'length = 6
             and a'left = 0 and b'left = 0 and b'right = 5;
  check_2 <= ya = rev_xor(x, not x) and unsigned(wa) = 10;
  check_3 <= yb = rev_xor(x(9 downto 4), x(5 downto 0)) and unsigned(wb) = 6;
end architecture;
