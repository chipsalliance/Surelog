-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_19.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-019): a SIGNAL or VARIABLE of an UNCONSTRAINED array
-- type takes its index range from its initial value (integer_vector :=
-- (1, 2, 3) is 0 to 2).  Values come from `in` ports, and each check_<n>
-- port is TRUE for every input.
-- EXPECTED TO FAIL: check_2 to check_4 are not proven on read_uhdm's
-- netlist: the bit_vector signal's initial value is lost (uhdm2rtlil
-- #2218), an integer_vector element compared with the narrow port a
-- zero-extends a (uhdm2rtlil #2219), and the aggregate (a, -a) is not
-- extended to the element width (uhdm2rtlil #2191).
entity lcs2016_19 is
  port ( a : in integer range -100 to 100 := 0;
         i : in natural range 0 to 2 := 0;
         y_o : out integer;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lcs2016_19 is
    signal s1 : integer_vector := (1, 2, 3);
    signal s2 : bit_vector := "1100";
    signal s3 : integer_vector := (0, 0);
begin

    s3 <= (a, -a);
    y_o <= s3(1);

    p1: process (a, i, s1, s2, s3) is
        variable v1 : integer_vector := (10, 20, 30);
    begin
        v1 := (10, 20, 30);
        v1(i) := a;
        check_1 <= s1'length = 3 and s1'left = 0 and s1'right = 2
                   and s1(i) = i + 1;
        check_2 <= v1'length = 3 and v1(i) = a
                   and (i = 1 or v1(2 - i) = (3 - i) * 10);
        check_3 <= s2'length = 4 and s2'left = 0 and s2(0) = '1' and s2(3) = '0';
        check_4 <= s3'length = 2 and s3(0) = a and s3(0) + s3(1) = 0;
    end process;

end architecture;
