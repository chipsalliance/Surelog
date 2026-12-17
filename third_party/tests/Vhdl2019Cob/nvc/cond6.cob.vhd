-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/cond6.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: conditional VARIABLE assignments whose waveform may be
-- `unaffected` (VHDL-2019 lets `when ... else unaffected` appear in a
-- sequential conditional assignment).  The upstream test chose the arms
-- with `now`; here an `in` port (t, the time in ns) chooses them, and each
-- upstream assertion is a check_<n> port that is TRUE for every input.
-- At t = 2 the second assignment's `unaffected` arm is chosen and v keeps
-- 5; nvc 1.23.1 assigns 66 there, so only the
-- default t = 0 is run under nvc.
entity cond6 is
    port ( t : in natural range 0 to 7 := 0;
           v1_o, v2_o : out integer;
           check_1, check_2 : out boolean );
end entity;

architecture test of cond6 is
begin

    p1: process (t) is
        type small_int is range 0 to 1000;
        variable v : small_int;
    begin
        v := 5;
        v := 1 when t = 5 else unaffected;
        v1_o <= integer(v);
        -- the upstream ran this at now = 0 ns: v stays 5
        check_1 <= v = 5 when t /= 5 else v = 1;
        v := 5 when t = 0 else unaffected when t = 2 else 66;
        v2_o <= integer(v);
        -- the upstream ran this at now = 1 ns: v = 66
        check_2 <= v = 66 when t = 1 else
                   v = 5 when t = 0 else
                   v = 5 when t = 2 else
                   v = 66;
    end process;

end architecture;
