-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/range4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: RANGE RECORDS -- T'range'record (a record type with left,
-- right and direction), T'range'value (the record of a subtype's range),
-- arrays of them, the predefined range_direction ordering, and a
-- function that tests membership through them.  The value tested comes
-- from an `in` port (the upstream tested 100), and each upstream
-- assertion is a check_<n> port, TRUE for every input.  The procedures
-- that took the range of a parameter-dependent subtype are dropped.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: set, built from T'range'value elements, is packed with 32-bit
-- left / right fields (uhdm2rtlil #2341).
package p1 is
    type a is range -10 to 0 ;
end package;

entity range4 is
    port ( x : in natural range 0 to 10000 := 100;
           in_o : out boolean;
           check_1, check_2, check_3 : out boolean ) ;
end entity ;

architecture arch of range4 is

    type ranges_t is array(natural range <>) of integer'range'record ;

    subtype a is integer range -10 to 0 ;
    subtype b is integer range 100 to 200 ;
    subtype c is integer range 4929 to 8388 ;
    subtype d is integer range 100 downto 3 ;

    constant set : ranges_t := (a'range'value, b'range'value, c'range'value) ;

    constant set2 : ranges_t := (
        ranges_t'element'(direction => ASCENDING, left => -10, right => 0),
        ranges_t'element'(direction => ASCENDING, left => 100, right => 200),
        ranges_t'element'(direction => ASCENDING, left => 4929, right => 8388)
    ) ;

    function in_range(x : in integer ; set : ranges_t) return boolean is
    begin
        for idx in set'range loop
            if set(idx).direction = ASCENDING then
                if x >= set(idx).left and x <= set(idx).right then
                    return true ;
                end if ;
            else
                if x >= set(idx).right and x <= set(idx).left then
                    return true ;
                end if ;
            end if ;
        end loop ;
        return false ;
    end function ;

    alias a1 is work.p1.a ;

    alias a1rr is a1'range'record ;

    constant a1v : a1rr := a1'range'value ;

    signal r : boolean ;

begin

    r <= in_range(x, set) ;
    in_o <= r ;

    check_1 <= r = (x = 0 or (x >= 100 and x <= 200) or (x >= 4929 and x <= 8388))
               and in_range(x, set2) = r ;
    -- the upstream values
    check_2 <= (in_range(100, set) and set = set2 and a1v.left = -10
                and a1v.right = 0 and a1v.direction = ascending) ;
    check_3 <= d'range'value /= c'range'value
               and (ascending > descending) = false
               and ascending = ascending
               and ascending < descending
               and ascending <= ascending
               and range_direction'range'value
                   = (left => ascending, right => descending, direction => ascending) ;

end architecture ;
