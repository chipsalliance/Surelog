-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 24.2, LCS-2016-061).
-- VHDL-2019: CONDITIONAL ANALYSIS directives inside a PACKAGE declaration
-- and body, inside a PROCESS statement part, inside a FUNCTION body and
-- inside a port list -- conditions on VHDL_VERSION (a relational `>=`),
-- TOOL_TYPE (`or`), a user identifier set with -vhdlcond / -D
-- (COB_WIDTH = "8"), `not`, and nested `if / `elsif / `else.  The data
-- comes from `in` ports; each check_<n> port is TRUE for every input.
package lrm_cond_analysis_local_pkg is
`if VHDL_VERSION >= "2019" then
    constant V : integer := 19;
`elsif VHDL_VERSION = "2008" then
    constant V : integer := 8;
`else
    constant V : integer := 0;
`end if
    function bump (x : integer) return integer;
end package;

package body lrm_cond_analysis_local_pkg is
    function bump (x : integer) return integer is
    begin
`if not (TOOL_TYPE = "FORMAL") then
        return x + 100;
`else
        return x;
`end if
    end function;
end package body;

use work.lrm_cond_analysis_local_pkg.all;

entity lrm_cond_analysis_local is
    port ( x : in integer range 0 to 99 := 1;
`if COB_WIDTH = "8" then
           b : in bit_vector(7 downto 0) := x"5A";
`else
           b : in bit_vector(3 downto 0) := x"A";
`end if
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_cond_analysis_local is
begin
    process (x) is
        variable y : integer;
    begin
`if TOOL_TYPE = "SIMULATION" or TOOL_TYPE = "SYNTHESIS" then
`if VHDL_VERSION >= "2019" then
        y := x + V;
`else
        y := -1;
`end if
`else
        y := -2;
`end if
        check_1 <= y = x + 19;
    end process;

    check_2 <= bump(x) = x + 100;
    check_3 <= b'length = 8;
end architecture;
