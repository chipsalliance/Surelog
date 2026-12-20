-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/regress/record40.vhd (nvc, GPL-3.0-or-later; a VHDL-2008 case
-- upstream).
-- VHDL-2019 (LCS-2016-019): a SIGNAL and a VARIABLE of a record type whose
-- element is an UNCONSTRAINED array take their constraint from their
-- INITIAL VALUE -- `signal registers : state_proto_t := (value =>
-- init_words(4))`, where upstream declared the signal of the constrained
-- subtype state_t -- the aggregate's element a call of a function that
-- builds a local array of its formal's size.  Upstream compared the whole
-- element once after 1 ns; here the element, its 'length and an element
-- picked by an `in` port are compared, beside the constrained subtype of
-- upstream.  Each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1, check_2 and check_4 are not proven on
-- read_uhdm's netlist: the record element initialised from the folded call
-- init_words(4) holds its elements reversed (uhdm2rtlil #2334), and the
-- variable r is never written (uhdm2rtlil #2328).
entity record40 is
    port ( k : in integer range 0 to 7 := 1;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of record40 is

    type int_array is array (integer range <>) of integer;

    type state_proto_t is record
        value : int_array;
    end record;

    subtype state_t is state_proto_t (value (0 to 3));

    function init_words (n : natural) return int_array is
        variable v : int_array (0 to n - 1);
    begin
        for i in 0 to n - 1 loop
            v (i) := i;
        end loop;
        return v;
    end function;

    signal registers : state_proto_t := (value => init_words (4));
    signal fixed : state_t := (value => init_words (4));

begin

    check_1 <= registers.value = (0, 1, 2, 3);
    check_2 <= registers.value'length = 4 and registers.value'left = 0
               and registers.value (k mod 4) = k mod 4;
    check_3 <= fixed = registers;

    process (k) is
        variable r : state_proto_t := (value => init_words (3));
    begin
        check_4 <= r.value'length = 3 and r.value (k mod 3) = k mod 3;
    end process;

end architecture;
