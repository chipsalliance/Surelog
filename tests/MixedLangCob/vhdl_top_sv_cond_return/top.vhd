-- MixedLangCob vhdl_top_sv_cond_return: a VHDL top whose functions use
-- VHDL-2019 CONDITIONAL RETURN statements (`return 8 when wide;`) to
-- compute the parameters of SystemVerilog module instances (a component's
-- generic map), from the top's generics and from a generate parameter.
-- Each check_<n> port is TRUE for every input value.
-- Oracle: golden.vhd, the SystemVerilog module written in VHDL, run under
-- nvc (--std=2019) with every check TRUE.
-- EXPECTED TO FAIL: check_1 to check_3 are not proven on read_uhdm's
-- netlist: the SV instances keep their default parameters -- pick_w's
-- conditional returns fold wrong at elaboration (Surelog #4809), and a
-- function call as an SV module's generic map actual is not folded
-- (Surelog #4810).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_cond_return is
  generic (WIDE : boolean := true; N : natural := 3);
  port (x : in  std_logic_vector(7 downto 0) := x"00";
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_cond_return is
  component sv_mul is
    generic (W : integer := 4; K : integer := 1);
    port (x : in  std_logic_vector(W - 1 downto 0);
          y : out std_logic_vector(W + 7 downto 0));
  end component;

  function pick_w (wide : boolean; n : natural) return natural is
  begin
    return 8 when wide;
    return 4 when n < 2;
    return 6;
  end function;

  function pick_k (i : natural) return natural is
  begin
    return 1 when i = 0;
    return 3 when i = 1;
    return 2 * i + 1;
  end function;

  constant W : natural := pick_w(WIDE, N);
  constant WN : natural := pick_w(false, 1);
  signal y0 : std_logic_vector(W + 7 downto 0);
  type y_arr is array (0 to 2) of std_logic_vector(WN + 7 downto 0);
  signal ys : y_arr;

  function times (v : std_logic_vector; k : natural; w : natural) return unsigned is
  begin
    return resize(unsigned(v) * to_unsigned(k, 8), w);
  end function;
begin
  u0 : sv_mul generic map (W => W, K => pick_k(N)) port map (x => x(W - 1 downto 0), y => y0);
  g : for i in 0 to 2 generate
    u : sv_mul generic map (W => WN, K => pick_k(i))
      port map (x => x(WN - 1 downto 0), y => ys(i));
  end generate;
  check_1 <= W = 8 and WN = 4 and unsigned(y0) = times(x, 7, 16);
  check_2 <= unsigned(ys(0)) = times(x(3 downto 0), 1, 12)
             and unsigned(ys(1)) = times(x(3 downto 0), 3, 12);
  check_3 <= unsigned(ys(2)) = times(x(3 downto 0), 5, 12);
end architecture;
