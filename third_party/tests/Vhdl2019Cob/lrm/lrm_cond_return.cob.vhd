-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 10.13).
-- VHDL-2019: CONDITIONAL RETURN STATEMENTS -- `return when c;` in a
-- procedure, which leaves the procedure early with its out formals as
-- written so far, and `return e when c;` in a function, a guarded return
-- that falls through to the next statement when c is false -- in
-- cascades, inside loops, and in a procedure called from a process.  The
-- data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
entity lrm_cond_return is
    port ( a : in natural range 0 to 255 := 37;
           b : in natural range 0 to 255 := 200;
           v : in bit_vector(7 downto 0) := x"28";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_cond_return is
    -- min / max / clamp as cascades of guarded returns.
    function clamp (x, lo, hi : natural) return natural is
    begin
        return lo when x < lo;
        return hi when x > hi;
        return x;
    end function;

    -- The position of the lowest '1', or 8 when there is none: a guarded
    -- return inside a loop.
    function lowest (x : bit_vector(7 downto 0)) return natural is
    begin
        for i in 0 to 7 loop
            return i when x(i) = '1';
        end loop;
        return 8;
    end function;

    -- q is written before each early exit; r only when no early exit.
    procedure classify (x : natural; lim : natural;
                        q : out natural; r : out natural) is
    begin
        q := 0;
        r := 0;
        return when x = 0;
        q := 1;
        return when x > lim;
        q := 2;
        r := lim - x;
    end procedure;

    function ref_lowest (x : bit_vector(7 downto 0)) return natural is
        variable k : natural := 8;
    begin
        for i in 7 downto 0 loop
            if x(i) = '1' then k := i; end if;
        end loop;
        return k;
    end function;

    function ref_clamp (x, lo, hi : natural) return natural is
    begin
        if x < lo then return lo; elsif x > hi then return hi; end if;
        return x;
    end function;
begin
    check_1 <= clamp(a, 50, 150) = ref_clamp(a, 50, 150);
    check_2 <= lowest(v) = ref_lowest(v) and lowest(x"28") = 3 and lowest(x"00") = 8;

    process (a, b)
        variable q, r : natural;
    begin
        classify(a, b, q, r);
        if a = 0 then
            check_3 <= q = 0 and r = 0;
        elsif a > b then
            check_3 <= q = 1 and r = 0;
        else
            check_3 <= q = 2 and r = b - a;
        end if;
    end process;

    check_4 <= clamp(b, a, 255) >= a and clamp(a, b, b) = b;
end architecture;
