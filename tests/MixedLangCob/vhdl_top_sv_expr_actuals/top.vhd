-- MixedLangCob vhdl_top_sv_expr_actuals: a VHDL top associating
-- EXPRESSIONS and PIECES with an SV module's ports -- an xor of two
-- signals, a concatenation and an aggregate of an `in` port, a bit of a
-- port and a literal as actuals; an `out` port associated in slices
-- (`y(3 downto 0) => r_lo, y(7 downto 4) => r_hi`), into a slice of a
-- signal, and left open.  Each check_<n> output is TRUE for every input
-- value.
-- Oracle: golden.vhd, the same top with sv_mix written in VHDL, run
-- under nvc (--std=2019) with every check TRUE.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: Surelog
-- binds resize(sum2(3 downto 0), 8), an operand of "=", to numeric_std's
-- SIGNED resize, which sign-extends the slice (Surelog #4748; the aggregate
-- actual of uhdm2rtlil #2268 is now right).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_expr_actuals is
  port (x, n : in std_logic_vector(3 downto 0);
        r : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_expr_actuals is
  component sv_mix is
    port (a : in  std_logic_vector(3 downto 0);
          b : in  std_logic_vector(3 downto 0);
          c : in  std_logic;
          y : out std_logic_vector(7 downto 0);
          p : out std_logic);
  end component;
  signal r_lo, r_hi : std_logic_vector(3 downto 0);
  signal w : std_logic_vector(11 downto 0);
  signal p1 : std_logic;
  signal sum1, sum2 : unsigned(4 downto 0);
begin
  u1 : sv_mix port map (a => x xor n, b => "00" & n(1 downto 0), c => x(3),
                        y(3 downto 0) => r_lo, y(7 downto 4) => r_hi, p => p1);
  u2 : sv_mix port map (a => (3 => n(0), 2 => n(0), others => '0'), b => "0011",
                        c => '0', y => w(9 downto 2), p => open);
  w(1 downto 0) <= "00";
  w(11 downto 10) <= "11";
  r <= r_hi & r_lo;

  sum1 <= resize(unsigned(x xor n), 5) + unsigned("00" & n(1 downto 0));
  sum2 <= resize(unsigned(std_logic_vector'(n(0) & n(0) & "00")), 5) + 3;
  check_1 <= unsigned(r_hi & r_lo) = shift_left(resize(sum1, 8), 1) when x(3) = '1'
             else unsigned(r_hi & r_lo) = resize(unsigned(std_logic_vector(sum1(3 downto 0))), 8);
  check_2 <= p1 = xor (x xor n);
  check_3 <= unsigned(w(9 downto 2)) = resize(sum2(3 downto 0), 8) and w(11 downto 10) = "11";
end architecture;
