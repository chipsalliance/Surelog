-- MixedLangCob vhdl_top_sv_inferred_signal: a VHDL top whose SIGNALS of
-- the unconstrained std_logic_vector type take their constraint from their
-- INITIAL VALUE (VHDL-2019, LCS-2016-019: `signal a : std_logic_vector :=
-- "1010010101"`, 0 to 9, `a2 ... := 10x"2A5"` and `signal b :
-- std_logic_vector := (5 downto 0 => '0')`, 0 to 5, the direction of the
-- index subtype), bound to the ports of a SystemVerilog module whose
-- width parameter is set from the signal's 'length.  Each check_<n> port
-- is TRUE for every input value.
-- Oracle: golden.vhd, sv_mix written in VHDL, under the same top, run
-- under nvc (--std=2019) with every check TRUE.
-- EXPECTED TO FAIL: check_1 and check_3 are not proven on read_uhdm's
-- netlist: Surelog gives b, initialised from the named aggregate (5 downto
-- 0 => '0'), no constraint, so u2 keeps W = 4 (Surelog #4755).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_inferred_signal is
  port (x : in std_logic_vector(9 downto 0) := "0000000000";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_inferred_signal is
  component sv_mix is
    generic (W : integer := 4);
    port (a   : in  std_logic_vector(W - 1 downto 0);
          b   : in  std_logic_vector(W - 1 downto 0);
          y   : out std_logic_vector(W - 1 downto 0);
          w_o : out std_logic_vector(7 downto 0));
  end component;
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
  u1 : sv_mix generic map (W => a'length)
    port map (a => a, b => a2, y => ya, w_o => wa);
  u2 : sv_mix generic map (W => b'length)
    port map (a => b, b => x(5 downto 0), y => yb, w_o => wb);
  check_1 <= a'length = 10 and a2'length = 10 and b'length = 6
             and a'left = 0 and b'left = 0 and b'right = 5;
  check_2 <= ya = rev_xor(x, not x) and unsigned(wa) = 10;
  check_3 <= yb = rev_xor(x(9 downto 4), x(5 downto 0)) and unsigned(wb) = 6;
end architecture;
