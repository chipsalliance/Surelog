-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/issue708.vhd (nvc, GPL-3.0-or-later).
-- A GENERIC PACKAGE with two generic TYPES and three generic FUNCTIONS
-- declared WITHOUT a default (the OSVVM ScoreboardGenericPkg header:
-- `function Match(Actual : ActualType; Expected : ExpectedType) return
-- boolean;`), analyzed as VHDL-2019.  The upstream was the package header
-- only; here its body uses the generic functions, the to_string formals
-- became to-integer ones (strings are not synthesizable), and it is
-- instantiated twice with explicit actuals: for bit_vector against
-- integer, and for integer against integer with a tolerance.  The values
-- come from `in` ports, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: in the
-- second instance of the generic package, sb_int, Surelog leaves the calls
-- of the generic functions unbound (Surelog #4703).
package ScoreboardGenericPkg is
  generic (
    type ExpectedType ;
    type ActualType ;
    function Match(Actual : ActualType ;
                   Expected : ExpectedType) return boolean ;
    function expected_to_int(A : ExpectedType) return integer ;
    function actual_to_int  (A : ActualType) return integer
  ) ;
  function Check (Actual : ActualType; Expected : ExpectedType) return boolean ;
  function Distance (Actual : ActualType; Expected : ExpectedType) return integer ;
end package;

package body ScoreboardGenericPkg is
  function Check (Actual : ActualType; Expected : ExpectedType) return boolean is
  begin
    return Match(Actual, Expected);
  end function;

  function Distance (Actual : ActualType; Expected : ExpectedType) return integer is
  begin
    return abs(actual_to_int(Actual) - expected_to_int(Expected));
  end function;
end package body;

package funcs is
  function bv_to_int (a : bit_vector(3 downto 0)) return integer;
  function same (a : integer) return integer;
  function bv_match (a : bit_vector(3 downto 0); e : integer) return boolean;
  function near (a : integer; e : integer) return boolean;
end package;

package body funcs is
  function bv_to_int (a : bit_vector(3 downto 0)) return integer is
    variable r : integer := 0;
  begin
    for i in a'range loop
      r := r * 2;
      if a(i) = '1' then
        r := r + 1;
      end if;
    end loop;
    return r;
  end function;

  function same (a : integer) return integer is
  begin
    return a;
  end function;

  function bv_match (a : bit_vector(3 downto 0); e : integer) return boolean is
  begin
    return bv_to_int(a) = e;
  end function;

  function near (a : integer; e : integer) return boolean is
  begin
    return abs(a - e) <= 2;
  end function;
end package body;

use work.funcs.all;

package sb_bv is new work.ScoreboardGenericPkg
  generic map (ExpectedType => integer, ActualType => bit_vector(3 downto 0),
               Match => bv_match, expected_to_int => same,
               actual_to_int => bv_to_int);

use work.funcs.all;

package sb_int is new work.ScoreboardGenericPkg
  generic map (ExpectedType => integer, ActualType => integer,
               Match => near, expected_to_int => same, actual_to_int => same);

use work.sb_bv;
use work.sb_int;

entity issue708 is
  port ( a : in bit_vector(3 downto 0) := "0000";
         e : in integer range 0 to 15 := 0;
         dist_o : out integer;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of issue708 is
  signal ai, ei : integer;
begin
  ei <= e;
  process (a) is
    variable r : integer;
  begin
    r := 0;
    for i in 3 downto 0 loop
      r := r * 2 + bit'pos(a(i));
    end loop;
    ai <= r;
  end process;

  dist_o <= sb_bv.Distance(a, e);
  check_1 <= sb_bv.Check(a, e) = (ai = ei);
  check_2 <= sb_bv.Distance(a, e) = abs(ai - ei);
  check_3 <= sb_int.Check(ai, e) = (ai - ei <= 2 and ei - ai <= 2)
             and sb_int.Distance(ai, e) = sb_bv.Distance(a, e);
end architecture;
