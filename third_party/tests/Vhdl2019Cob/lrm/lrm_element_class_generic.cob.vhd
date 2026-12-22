-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.3, 16.2.3, LCS-2016-059).
-- VHDL-2019: a generic ARRAY TYPE whose ELEMENT is a DISCRETE TYPE CLASS
-- (`type V is array (natural range <>) of type is (<>)`), on generic
-- functions instantiated with bit_vector, with an array of a user
-- enumeration and with an array of an integer subtype: the functions read
-- the anonymous element type through V'element -- 'low, 'high, 'pos,
-- 'succ -- to rotate each element through its type's values
-- and to sum their positions.  The data comes from `in` ports; each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: read_uhdm refuses possum's loop over x'range when the
-- actual is another call's result, sum_s(rot_s(sv, 1)) ("a bound read_uhdm
-- cannot unroll", #2332; uhdm2rtlil #2400).
package lrm_element_class_generic_pkg is
    type state is (idle, load, run, done, err);
    type state_vec is array (natural range <>) of state;
    subtype digit is integer range 0 to 9;
    type digit_vec is array (natural range <>) of digit;
end package;

use work.lrm_element_class_generic_pkg.all;

entity lrm_element_class_generic is
    port ( s : in natural range 0 to 4 := 2;
           d : in natural range 0 to 9 := 7;
           b : in bit_vector(0 to 3) := "1101";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_element_class_generic is
    -- Each element advanced by k positions, wrapping at the type's ends.
    function rotate generic (type V is array (natural range <>) of type is (<>))
        parameter (x : V; k : natural) return V is
        variable r : V(x'range) := x;
    begin
        for i in x'range loop
            for j in 1 to k loop
                if r(i) = V'element'high then
                    r(i) := V'element'low;
                else
                    r(i) := V'element'succ(r(i));
                end if;
            end loop;
        end loop;
        return r;
    end function;

    function possum generic (type V is array (natural range <>) of type is (<>))
        parameter (x : V) return integer is
        variable n : integer := 0;
    begin
        for i in x'range loop
            n := n + V'element'pos(x(i)) - V'element'pos(V'element'low);
        end loop;
        return n;
    end function;

    function rot_s is new rotate generic map (V => state_vec);
    function rot_d is new rotate generic map (V => digit_vec);
    function rot_b is new rotate generic map (V => bit_vector);
    function sum_s is new possum generic map (V => state_vec);
    function sum_d is new possum generic map (V => digit_vec);
    function sum_b is new possum generic map (V => bit_vector);

    signal sv : state_vec(0 to 2) := (others => idle);
    signal dv : digit_vec(1 to 2) := (others => 0);
begin
    sv <= (state'val(s), state'val((s + 1) mod 5), err);
    dv <= (d, 9 - d);

    check_1 <= sum_s(rot_s(sv, 1)) = (s + 1) mod 5 + (s + 2) mod 5 + 0;
    check_2 <= sum_d(rot_d(dv, 3)) = (d + 3) mod 10 + (12 - d) mod 10;
    check_3 <= rot_b(b, 1) = not b and sum_b(b) + sum_b(rot_b(b, 1)) = 4
               and rot_b(b, 2) = b;
    check_4 <= rot_s(sv, 5) = sv and rot_d(dv, 10) = dv and sum_s(sv) = s + (s + 1) mod 5 + 4;
end architecture;
