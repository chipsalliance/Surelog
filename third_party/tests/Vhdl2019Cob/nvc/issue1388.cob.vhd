-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1388.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a generic subprogram over an anonymous generic array type
-- (`type A is array(type is (<>)) of type is private`), using x'index,
-- x'subtype and idx'pred / 'succ, INSTANTIATED twice under one name
-- (`function reverse is new generic_reverse generic map (A => ...)`, for
-- integer_vector and std_logic_vector), the calls resolved by overload.
-- The vectors the test reversed are `in` ports (the textio display
-- procedures are dropped), and each upstream result is a check_<n> port
-- that is TRUE for every input.
-- EXPECTED TO FAIL: check_1, check_2 and check_4 are not proven on
-- read_uhdm's netlist: Surelog folds idx'length, idx being x'index of the
-- unconstrained formal x, to 0, so generic_reverse takes its early return
-- and gives its argument back unreversed (Surelog #4807).
library ieee ;
    use ieee.std_logic_1164.all ;

entity issue1388 is
    port ( a_i : in std_logic_vector(15 to 20) := "01HL10" ;
           p_i : in integer_vector(4 to 5) := (1, 2) ;
           b_o : out std_logic_vector(15 to 20) ;
           q_o : out integer_vector(4 to 5) ;
           check_1, check_2, check_3, check_4 : out boolean ) ;
end entity ;

architecture arch of issue1388 is

    -- No direct calling convention so it needs to be a generic?
    function generic_reverse generic (
        type A is array(type is (<>)) of type is private
    ) parameter(x : A) return A is
        subtype idx is x'index ;
        variable rv     : x'subtype := x ;
        variable inidx  : idx := x'right ;
    begin
        -- null or single element arrays are the same as the original
        if idx'length < 2 then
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

    -- Instantiate for the different array types
    function reverse is new generic_reverse generic map(A => integer_vector) ;
    function reverse is new generic_reverse generic map(A => std_logic_vector) ;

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
        y := reverse(x) ;
        a := a_i ;
        b := reverse(a) ;
        d := reverse(c) ;
        p := p_i ;
        q := reverse(p) ;
        b_o <= b ;
        q_o <= q ;
        check_1 <= y = (8, 7, 6, 5, 4, 3, 2, 1) ;
        check_2 <= b = (a(20), a(19), a(18), a(17), a(16), a(15)) ;
        check_3 <= d = "1" ;
        check_4 <= q = (p(5), p(4)) ;
    end process ;

end architecture ;
