-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 16.2.3, 5.2.1, LCS-2016-099).
-- VHDL-2019: RANGE RECORDS (`integer'range'record`) as the RETURN TYPE and
-- FORMAL of functions -- `inner (r)` shrinks a range by one at each end
-- whatever its direction -- built from O'range'value of an ascending and a
-- descending port, held in a variable, compared with record aggregates and
-- used to bound loops in the record's own direction (`if r.direction =
-- descending`).  The data comes from `in` ports; each check_<n> port is
-- TRUE for every input.
entity lrm_range_record_func is
    port ( u : in bit_vector(0 to 7) := x"3C";
           d : in bit_vector(11 downto 4) := x"A6";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_range_record_func is
    subtype rr_t is integer'range'record;

    function inner (r : rr_t) return rr_t is
    begin
        if r.direction = ascending then
            return (left => r.left + 1, right => r.right - 1, direction => ascending);
        else
            return (left => r.left - 1, right => r.right + 1, direction => descending);
        end if;
    end function;

    -- the bits of b over r, in r's direction, packed from bit 0 up
    function pick (b : bit_vector; r : rr_t) return natural is
        variable n, w : natural;
    begin
        n := 0;
        w := 1;
        if r.direction = ascending then
            for i in r.left to r.right loop
                if b(i) = '1' then n := n + w; end if;
                w := w * 2;
            end loop;
        else
            for i in r.left downto r.right loop
                if b(i) = '1' then n := n + w; end if;
                w := w * 2;
            end loop;
        end if;
        return n;
    end function;

    function bits (b : bit_vector) return natural is
        variable n : natural := 0;
    begin
        for i in b'range loop
            if b(i) = '1' then n := n + 1; end if;
        end loop;
        return n;
    end function;

    signal ru, rd : rr_t;
    signal pu, pd : natural;
begin
    process (u, d) is
        variable r : rr_t;
    begin
        r := inner(u'range'value);
        ru <= r;
        pu <= pick(u, r);
        r := inner(d'range'value);
        rd <= r;
        pd <= pick(d, r);
    end process;

    check_1 <= ru = (left => 1, right => 6, direction => ascending)
               and rd = (left => 10, right => 5, direction => descending);
    check_2 <= pu = pick(u, (1, 6, ascending)) and pd = pick(d, (10, 5, descending));
    check_3 <= bits(u(1 to 6)) <= 6 and pu < 64 and pd < 64;
    check_4 <= (pu mod 2 = 1) = (u(1) = '1') and (pd mod 2 = 1) = (d(10) = '1');
end architecture;
