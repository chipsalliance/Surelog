-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1274.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: arrays whose ELEMENT is an unconstrained array
-- (arr2_t of arr_t), a record with unconstrained elements, and objects
-- whose constraints come partly from the declaration and partly from the
-- initial value: arr2_t(0 to 24) := carr2(25 to 49) takes its element
-- constraint from the value, t_rec(g(20 to 22)) := crec takes f's range
-- from the value, and arr2_t(open)(10 to 13) takes its index range from
-- it.  The upstream bad index read (arr12(0)(3), "out of range") is
-- dropped.  An `in` port picks the element read, and each upstream
-- assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist:
-- 'left / 'right of a record element and of 'element are not evaluated,
-- and a signal initialised from a slice of a constant loses its value
-- (read_uhdm defects, not Surelog's).
entity issue1274 is
    port ( i : in natural range 0 to 24 := 0;
           j : in natural range 0 to 3 := 3;
           val_o : out integer;
           check_1, check_2, check_3, check_4 : out boolean );
end entity issue1274;

architecture beh of issue1274 is
    type arr_t is array (natural range<>) of integer;
    type arr2_t is array (natural range<>) of arr_t; -- element is unconstrained (allowed in 2019)
    function init return arr2_t is
        variable r : arr2_t(0 to 99)(0 to 3);
    begin
        for k in r'range loop
            for m in 0 to 3 loop
                r(k)(m) := 4 * k + m;
            end loop;
        end loop;
        return r;
    end function;
    constant carr2 : arr2_t(0 to 99)(0 to 3) := init;
    signal arr12 : arr2_t(0 to 24) := carr2(25 to 49);
    signal val : integer;

    type t_rec is record
        f, g : bit_vector;
    end record;

    constant crec : t_rec(f(10 to 13), g(0 to 2)) := ("1010", "111");
    signal srec : t_rec(g(20 to 22)) := crec;

    signal arr13 : arr2_t(open)(10 to 13) := carr2(25 to 49);
begin
    val <= arr12(i)(j);
    val_o <= val;

    check_1 <= arr12'left = 0 and arr12'right = 24
               and arr12'element'left = 0 and arr12'element'right = 3
               and val = 4 * (25 + i) + j;
    check_2 <= crec.f'left = 10 and crec.f'right = 13
               and crec.g'left = 0 and crec.g'right = 2;
    check_3 <= srec.f'left = 10 and srec.f'right = 13
               and srec.g'left = 20 and srec.g'right = 22
               and srec.f = "1010" and srec.g = "111";
    check_4 <= arr13'left = 25 and arr13'right = 49
               and arr13'element'left = 10 and arr13'element'right = 13
               and arr13(25 + i)(10 + j) = 4 * (25 + i) + j;
end architecture beh;
