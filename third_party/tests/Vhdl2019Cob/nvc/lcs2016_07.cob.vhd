-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_07.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-007): SEQUENTIAL BLOCK statements inside a process,
-- labelled and unlabelled, whose declarations (a variable that hides the
-- process's own variable of another type, a constant) are elaborated on
-- every entry.  The upstream case only checked visibility; here the
-- values come from `in` ports, and each check_<n> port is TRUE for every
-- input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- block's v is read and written as the process's v (uhdm2rtlil #2216),
-- and the block variable does not restart at its initial value
-- (uhdm2rtlil #2217).
entity lcs2016_07 is
  port ( a : in integer range -100 to 100 := 0;
         b : in bit := '0';
         y_o : out integer;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lcs2016_07 is
begin

    p1: process (a, b) is
        variable v : bit := '1';
        variable r : integer;
    begin
        v := b;
        b1: block is
            variable v : integer := 1;   -- hides p1's v
            constant c : boolean := true;
        begin
            check_1 <= v = 1;            -- re-initialised on each entry
            v := a * 2;
            r := v + 1;
            check_2 <= c and v = 2 * a;
        end block b1;
        check_3 <= v = b and r = 2 * a + 1;  -- p1's v is untouched
        block is
            variable w : integer := 0;
        begin
            w := r - 1;
            y_o <= w;
            check_4 <= w = 2 * a;
        end block;
    end process;

end architecture;
