-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1700.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a RESOLUTION INDICATION on the subtype of a record element,
-- both through a named resolved subtype (named1, named2 :
-- resolved_boolean) and written in place (anon1, anon2 : resolved
-- boolean).  The upstream only declared the signal and checked that its
-- resolution reported no error; here `in` ports drive each element, one
-- element (named2) has a second driver that is always false and is
-- resolved by the user function, and check_<n> ports are TRUE for every
-- input value.
entity issue1700 is
    port ( a, b, c, d : in boolean := false;
           qa, qb, qc, qd : out boolean;
           check_1, check_2 : out boolean );
end entity;

architecture test of issue1700 is
    function resolved(s : boolean_vector) return boolean is
        variable result : boolean := false;
        variable failed : boolean := false;
    begin
        for i in s'range loop
            if s(i) then
                failed := failed or result;
                result := true;
            end if;
        end loop;

        assert not failed report "multiple drivers" severity error;
        return result;
    end function;

    subtype resolved_boolean is resolved boolean;

    type rec_t is record
        named1 : resolved_boolean;
        named2 : resolved_boolean;
        anon1  : resolved boolean;
        anon2  : resolved boolean;
    end record;

    signal r : rec_t := (others => false);
begin
    r.named1 <= a;
    r.named2 <= c;
    r.named2 <= false;   -- a second driver, resolved away
    r.anon1  <= b;
    r.anon2  <= d;

    qa <= r.named1;
    qb <= r.anon1;
    qc <= r.named2;
    qd <= r.anon2;

    check_1 <= r.named1 = a and r.anon1 = b and r.anon2 = d;
    check_2 <= r.named2 = c;
end architecture;
