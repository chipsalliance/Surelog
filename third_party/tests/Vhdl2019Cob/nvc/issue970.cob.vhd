-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue970.vhd (nvc, GPL-3.0-or-later; test case from
-- Brian Padalino).
-- VHDL-2019: a GENERIC SUBPROGRAM over an anonymous generic ARRAY type,
-- `type t is array(type is (<>)) of type is private`, with
-- x'index, x'subtype and idx'pred / 'succ in its body, called with an
-- inline `generic map (x'subtype)`.  The vectors the test reversed are
-- `in` ports (the textio display procedure is dropped), and each
-- upstream result is a check_<n> port that is TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_3 are not proven on read_uhdm's
-- netlist: reverse(x), evaluated at compile time, reads x(i) as bit i
-- (check_1, uhdm2rtlil #2344), and the variables c and x, read but never
-- written, do not take their initial values (check_3, uhdm2rtlil #2328).
library ieee ;
    use ieee.std_logic_1164.all ;

entity issue970 is
    port ( a_i : in std_logic_vector(15 to 20) := "01HL10" ;
           p_i : in integer_vector(4 to 5) := (1, 2) ;
           b_o : out std_logic_vector(15 to 20) ;
           q_o : out integer_vector(4 to 5) ;
           check_1, check_2, check_3, check_4 : out boolean ) ;
end entity ;

architecture arch of issue970 is

    -- naive generic reverse algorithm
    function reverse generic (
        type t is array(type is (<>)) of type is private
    ) parameter(x : t) return t is
        subtype idx is x'index ;
        variable rv     : x'subtype := x ;
        variable inidx  : idx := x'right ;
    begin
        -- null or single element arrays are the same as the original
        if x'length < 2 then
            return rv ;
        end if ;

        -- fill in right -> left
        for outidx in x'range loop
            rv(inidx) := x(outidx) ;

            -- only increment if we aren't done
            -- note: /= not passed in via generics
            if inidx /= x'left then
                if x'ascending = true then
                    inidx := idx'pred(inidx) ;
                else
                    inidx := idx'succ(inidx) ;
                end if ;
            end if ;
        end loop ;

        return rv ;
    end function ;

begin

    tb : process (a_i, p_i)
        variable x : integer_vector(0 to 7) := (1, 2, 3, 4, 5, 6, 7, 8) ;
        variable y : integer_vector(0 to 7) ;
        variable a : std_logic_vector(15 to 20) ;
        variable b : a'subtype ;
        variable c : std_logic_vector(9 to 9) := (9 => '1') ;
        variable d : c'subtype ;
        variable p : integer_vector(4 to 5) ;
        variable q : p'subtype ;
    begin
        y := reverse generic map(x'subtype)(x) ;
        a := a_i ;
        b := reverse generic map(a'subtype)(a) ;
        d := reverse generic map(c'subtype)(c) ;
        p := p_i ;
        q := reverse generic map(p'subtype)(p) ;
        b_o <= b ;
        q_o <= q ;
        -- the upstream displayed (8, 7, ..., 1), the reversed a, (9 => '1')
        -- and (2, 1)
        check_1 <= y = (8, 7, 6, 5, 4, 3, 2, 1) ;
        check_2 <= b = (a(20), a(19), a(18), a(17), a(16), a(15)) ;
        check_3 <= d = "1" ;
        check_4 <= q = (p(5), p(4)) ;
    end process ;

end architecture ;
