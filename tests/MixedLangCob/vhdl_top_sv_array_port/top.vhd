-- MixedLangCob vhdl_top_sv_array_port: a VHDL top binding a signal of a
-- VHDL array type (array (0 to 3) of std_logic_vector(7 downto 0)) to an
-- SV module's port of the same type, imported from the VHDL package:
-- element i in VHDL must be element i in SV.  check_1 is TRUE for every
-- input.
-- Oracle: golden.vhd, sv_sum.sv written in VHDL, run under nvc
-- (--std=2019) with every check TRUE.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- SV port of the generated `typedef byte_t word_arr [0:3]` is imported one
-- element wide (uhdm2rtlil #2202, a reader defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.arr_pkg.all;
entity vhdl_top_sv_array_port is
  port (b0, b1, b2, b3 : in std_logic_vector(7 downto 0) := x"00";
        sum : out std_logic_vector(9 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_array_port is
  component sv_sum is
    port (w : in word_arr; first, last : out std_logic_vector(7 downto 0);
          sum : out std_logic_vector(9 downto 0));
  end component;
  signal w : word_arr;
  signal f, l : std_logic_vector(7 downto 0);
  signal s : std_logic_vector(9 downto 0);
begin
  w <= (b0, b1, b2, b3);
  u : sv_sum port map (w => w, first => f, last => l, sum => s);
  sum <= s;
  check_1 <= f = b0 and l = b3
             and unsigned(s) = resize(unsigned(b0), 10) + unsigned(b1) + unsigned(b2) + unsigned(b3);
end architecture;
