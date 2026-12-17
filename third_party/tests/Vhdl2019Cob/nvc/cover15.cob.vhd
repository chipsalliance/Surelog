-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/cover15.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a CONDITIONAL RETURN expression,
-- `return 0 when c1 else 10 when c2 else ... else 40;`.  The upstream
-- function took the simulation time; here it takes an integer (the time
-- in ns) from an `in` port, and the values the upstream reported are
-- check_<n> ports, TRUE for every input.
entity cover15 is
    port ( t : in integer range 0 to 63 := 1;
           r : out integer;
           check_1, check_2 : out boolean );
end cover15;

architecture test of cover15 is

    function crop_and_saturate(p : in integer) return integer is
    begin
        return 0 when (p < 10) else
               10 when (p < 20) else
               20 when (p < 30) else
               30 when (p < 40) else
               40;
    end function;

    signal r_s : integer;
begin

    r_s <= crop_and_saturate(t);
    r <= r_s;

    check_1 <= r_s = (t / 10) * 10 when t < 40 else r_s = 40;
    -- the upstream reported 0, 10 and 20 at 1, 11 and 21 ns
    check_2 <= r_s = 0 when t = 1 else
               r_s = 10 when t = 11 else
               r_s = 20 when t = 21 else
               true;

end architecture;
