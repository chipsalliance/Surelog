-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1460.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a generic package whose generic is an anonymous array type
-- (`array (type is range <>) of type is private`), with a function whose
-- formals are typed ArrayType'index and ArrayType'element and which
-- declares a local of ArrayType(1 to Size).  Instantiated for
-- integer_vector.  The fill value comes from an `in` port, and the
-- upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- aggregate (others => iValue) does not extend the narrow integer to the
-- element width (a read_uhdm defect, not Surelog's).
package ArrayGenericUsagePkg is
  generic (type ArrayType is array (type is range <>) of type is private ) ;

  function CreateArray(Size : ArrayType'index ; iValue : ArrayType'element) return ArrayType ;

end package ArrayGenericUsagePkg ;

package body ArrayGenericUsagePkg is

  function CreateArray(Size : ArrayType'index ; iValue : ArrayType'element) return ArrayType is
    variable A : ArrayType(1 to Size) := (others => iValue) ;
  begin
    return A ;
  end function CreateArray ;

end package body ArrayGenericUsagePkg ;


entity issue1460 is
  port ( n : in integer range -1000 to 1000 := 42;
         v_o : out integer_vector(1 to 3);
         check_1, check_2 : out boolean );
end entity;

architecture test of issue1460 is
  package p is new work.ArrayGenericUsagePkg generic map (integer_vector);
begin

  process (n) is
    variable v : integer_vector(1 to 3);
  begin
    v := p.CreateArray(3, n);
    v_o <= v;
    check_1 <= v = (n, n, n);
    -- the upstream value
    check_2 <= p.CreateArray(3, 42) = (42, 42, 42);
  end process;

end architecture;
