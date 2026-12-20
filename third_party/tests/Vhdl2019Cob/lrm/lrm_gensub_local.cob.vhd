-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.2.1 / 4.4, generic subprograms).
-- VHDL-2019: a GENERIC SUBPROGRAM declared, and INSTANTIATED twice, in a
-- PROCESS declarative part -- with a type generic and a generic operator
-- defaulted by box (`function "+" (l, r : t) return t is <>`), and
-- with the `parameter` keyword before its formal list -- and a second one
-- declared and instantiated in the declarative part of a FUNCTION, called
-- from a concurrent assignment.  The data comes from `in` ports; each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: twice_xor
-- returns the call swap_bv(...), whose body returns from an if / else, and
-- reads 0 (uhdm2rtlil #2330).
entity lrm_gensub_local is
    port ( x : in integer range -100 to 100 := 2;
           b : in bit_vector(3 downto 0) := "1010";
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_gensub_local is
    function twice_xor (v : bit_vector(3 downto 0)) return bit_vector is
        function swap generic (type t) parameter (a, b : t; s : boolean)
            return t is
        begin
            if s then return b; else return a; end if;
        end function;
        function swap_bv is new swap generic map (t => bit_vector(3 downto 0));
    begin
        return swap_bv(v, v xor "1111", v(0) = '1');
    end function;
begin
    process (x, b) is
        function add3 generic (type t; function "+" (l, r : t) return t is <>)
            parameter (a, b, c : t) return t is
        begin
            return a + b + c;
        end function;
        function add3_int is new add3 generic map (t => integer);
        function "+" (l, r : bit_vector) return bit_vector is
        begin
            return l xor r;
        end function;
        function add3_bv is new add3 generic map (t => bit_vector(3 downto 0));
    begin
        check_1 <= add3_int(x, 3, -1) = x + 2;
        check_2 <= add3_bv(b, "0001", "0010") = (b xor "0011");
    end process;

    check_3 <= twice_xor(b) = b when b(0) = '0' else twice_xor(b) = not b;
end architecture;
