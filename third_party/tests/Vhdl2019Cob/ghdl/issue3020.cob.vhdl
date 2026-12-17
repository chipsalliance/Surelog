-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3020 (gt.vhdl and tb.vhdl, GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: GENERIC PROCEDURES declared in a package with the
-- `parameter` keyword before their formal list: one with a single type
-- generic, one with two type generics and a generic function defaulted
-- by box (`function is_part_of(a : gt_generic_type_a; b :
-- gt_generic_type_b) return boolean is <>`), each instantiated in the
-- package (`procedure slv_is_a_part_of_b is new gt_is_a_part_of_b
-- generic map (...)`).  The upstream procedures asserted and then waited
-- on their signal parameters, as concurrent procedure calls; here they
-- return the result through an `out` parameter, are called from a
-- process on `in` ports, and check_<n> ports are TRUE for every input.
-- EXPECTED TO FAIL: check_2 and check_3 are not proven on read_uhdm's
-- netlist: a generic procedure instance does not call its box-defaulted
-- generic function (uhdm2rtlil #2201, a reader defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;

package gt_dummy_pkg is
    procedure gt_equal
    generic (type gt_generic_type)
    parameter (
        value_1 : gt_generic_type;
        value_2 : gt_generic_type;
        result  : out boolean
    );

    procedure slv_equal is new gt_equal
        generic map (gt_generic_type => std_logic_vector);

    function is_part_of(a : std_logic; b : std_logic_vector) return boolean;

    procedure gt_is_a_part_of_b
    generic (
        type gt_generic_type_a;
        type gt_generic_type_b;
        function is_part_of(a : gt_generic_type_a; b : gt_generic_type_b) return boolean is <>
    )
    parameter (
        value_a : gt_generic_type_a;
        value_b : gt_generic_type_b;
        result  : out boolean
    );

    procedure slv_is_a_part_of_b is new gt_is_a_part_of_b
        generic map (gt_generic_type_a => std_logic, gt_generic_type_b => std_logic_vector);
end package gt_dummy_pkg;

package body gt_dummy_pkg is
    procedure gt_equal
    generic (type gt_generic_type)
    parameter (
        value_1 : gt_generic_type;
        value_2 : gt_generic_type;
        result  : out boolean
    ) is
    begin
        result := value_1 = value_2;
    end procedure gt_equal;

    function is_part_of(a : std_logic; b : std_logic_vector) return boolean is
        variable a_was_found_in_b : boolean := false;
    begin
        for i in b'range loop
            if a = b(i) then
                a_was_found_in_b := true;
                exit;
            end if;
        end loop;
        return a_was_found_in_b;
    end function is_part_of;

    procedure gt_is_a_part_of_b
    generic (
        type gt_generic_type_a;
        type gt_generic_type_b;
        function is_part_of(a : gt_generic_type_a; b : gt_generic_type_b) return boolean is <>
    )
    parameter (
        value_a : gt_generic_type_a;
        value_b : gt_generic_type_b;
        result  : out boolean
    ) is
    begin
        result := is_part_of(value_a, value_b);
    end procedure gt_is_a_part_of_b;
end package body gt_dummy_pkg;

library ieee;
use ieee.std_logic_1164.all;
use work.gt_dummy_pkg.all;

entity issue3020 is
    port ( e : in std_logic := '1';
           v, w : in std_logic_vector(3 downto 0) := x"2";
           eq_o : out boolean;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture behav of issue3020 is
begin
    process (e, v, w) is
        variable eq, part : boolean;
        variable ref : boolean;
    begin
        slv_equal(v, w, eq);
        slv_is_a_part_of_b(e, v, part);
        ref := false;
        for i in v'range loop
            if v(i) = e then
                ref := true;
            end if;
        end loop;
        eq_o <= eq;
        check_1 <= eq = (v = w);
        check_2 <= part = ref;
        slv_is_a_part_of_b('1', x"2", part);
        check_3 <= part;
    end process;
end architecture;
