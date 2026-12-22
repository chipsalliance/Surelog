-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/arith6.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: INTEGER is (at least) 64 bits: integer'low is below -2**32,
-- an uninitialised integer variable starts at integer'low, and products
-- of a port value beyond 32 bits are exact.  Upstream doubled
-- integer'low (an overflow error); here the products stay in range.  The
-- operands come from `in` ports, and each check_<n> port is TRUE for every
-- input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- variable i, read but never written, does not take its implicit initial
-- value integer'low -- the predefined INTEGER int_typespec Surelog writes
-- has no range (Surelog #4806).
entity arith6 is
  port ( a : in natural range 0 to 1023 := 0;
         b : in integer range -512 to 511 := 0;
         p_o : out integer;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of arith6 is
begin
    process (a, b) is
        variable i : integer;
        variable p : integer;
    begin
        p := a * 2 ** 33;
        p_o <= p;
        check_1 <= i < -2 ** 32 and i = integer'low;
        check_2 <= p / 2 ** 33 = a and (p > 2 ** 32) = (a > 0);
        check_3 <= (b * 2 ** 40) / 2 ** 40 = b
                   and ((b * 2 ** 40) < 0) = (b < 0);
    end process;
end architecture;
