-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_49.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-049): CALLING an UNINSTANTIATED generic subprogram
-- directly, with a generic map and a (named or positional) parameter map:
-- `func1 generic map (integer) parameter map (a, b)`.  A generic function
-- and a generic procedure, each called with three type actuals.  Values
-- come from `in` ports, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: Surelog rejects `parameter map`, and leaves a generic
-- procedure called with an inline generic map unbound (Surelog #4678).
entity lcs2016_49 is
  port ( a : in integer range -1000 to 1000 := 0;
         b : in bit := '0';
         v : in bit_vector(3 downto 0) := "0000";
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lcs2016_49 is
    function func1 generic (type t) (x, y : t) return t is
    begin
        return x;
    end function;

    procedure proc1 generic (type t) (x : t; variable o : out t) is
    begin
        o := x;
    end procedure;
begin

    process (a, b, v) is
        variable r1 : integer;
        variable r2 : bit;
        variable r3 : bit_vector(3 downto 0);
    begin
        r1 := func1 generic map (integer) parameter map (a, a + 1);
        proc1 generic map (bit) (b, r2);
        proc1 generic map (t => bit_vector(3 downto 0))
              parameter map (x => v, o => r3);
        check_1 <= r1 = a;
        check_2 <= r2 = b;
        check_3 <= r3 = v;
        check_4 <= func1 generic map (t => bit)
                         parameter map (y => b, x => not b) = not b;
    end process;

end architecture;
