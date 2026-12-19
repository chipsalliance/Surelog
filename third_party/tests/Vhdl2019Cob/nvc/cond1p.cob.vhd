-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/cond1.vhd and test/parse/issue604.vhd (nvc,
-- GPL-3.0-or-later; named cond1p here, NvcRegress's cond1 being another
-- case).
-- VHDL-2019 (LRM 24.2): CONDITIONAL ANALYSIS on the standard tool
-- identifiers TOOL_TYPE, TOOL_NAME, TOOL_VERSION and VHDL_VERSION, with
-- `and`, `not` and parentheses, `elsif` chains, `if` nested in a branch,
-- both ends (`end` and `end if`), and `warning / `error directives that
-- only the branches not analyzed would reach.  The upstream packages
-- held constants for one tool; here each tool type (a simulator such as
-- nvc, a synthesis tool such as Surelog -elabuhdm -synth) is sent down its
-- own branch, every branch declares the same values, and a check_<n> port
-- is TRUE only when the branch analyzed is one of those.  The values are
-- combined with an `in` port.
package cond1p_pkg is
  `if TOOL_NAME = "false" then
  `error "Should not be here"
  constant D : integer := 1;
  `else
  constant C : integer := 1;
  `end if

  `warning "cond1p: conditional analysis reached the package"

  `if not (TOOL_TYPE = "SIMULATION") and not (TOOL_TYPE = "SYNTHESIS") then
  `error "TOOL_TYPE is neither SIMULATION nor SYNTHESIS"
  `end

  `if TOOL_TYPE = "SYNTHESIS" then
    `if TOOL_NAME = "Vivado" then
    constant MASK : bit_vector(7 downto 0) := x"00";
    `else
    constant MASK : bit_vector(7 downto 0) := x"a5";
    `end
  `else
    `if TOOL_NAME = "Riviera-PRO" then
    constant MASK : bit_vector(7 downto 0) := x"00";
    `elsif TOOL_TYPE /= "SYNTHESIS" and TOOL_NAME /= "" then
    constant MASK : bit_vector(7 downto 0) := x"a5";
    `else
    constant MASK : bit_vector(7 downto 0) := x"ff";
    `end
  `end

  `if TOOL_NAME = "ghdl" then
  `warning "Tool is GHDL"
  constant K : natural := 0;
  `elsif TOOL_NAME = "foobar" then
  `error "error"
  `elsif TOOL_VERSION >= "" then
  constant K : natural := 3;
  `else
  `error "Should not reach here"
  `end if

  `if VHDL_VERSION = "1993" then
  constant V : natural := 93;
  `elsif VHDL_VERSION >= "2019" then
  constant V : natural := 19;
  `else
  constant V : natural := 8;
  `end if
end package;

use work.cond1p_pkg.all;

entity cond1p is
  port ( x : in bit_vector(7 downto 0) := x"00";
         y : out bit_vector(7 downto 0);
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of cond1p is
begin
  y <= x xor MASK;
  check_1 <= C = 1;
  check_2 <= (x xor MASK) = (x xor x"a5");
  check_3 <= K = 3;
  check_4 <= V = 19;
end architecture;
