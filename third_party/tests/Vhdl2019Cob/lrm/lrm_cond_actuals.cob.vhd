-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.7.1 / 9.2.10, LCS-2016-006).
-- VHDL-2019: CONDITIONAL EXPRESSIONS as the ACTUALS of a PORT MAP --
-- `x => a when sel else b` on an integer port, `v => p when sel else not p`
-- on a bit_vector port, a three-way `... when ... else ... when ... else`,
-- on an entity instantiated twice,
-- and a conditional expression as a concurrent check.  The data comes from
-- `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: `y2 = a +
-- b + 1` in the else arm of the conditional is computed with a + b
-- zero-extended (uhdm2rtlil #2329).
entity lrm_cond_actuals_add is
    port ( x : in integer range -64 to 63;
           v : in bit_vector(3 downto 0);
           y : out integer range -64 to 63;
           w : out bit_vector(3 downto 0) );
end entity;

architecture rtl of lrm_cond_actuals_add is
begin
    y <= x + 1;
    w <= v rol 1;
end architecture;

entity lrm_cond_actuals is
    port ( a : in integer range -20 to 20 := 3;
           b : in integer range -20 to 20 := -5;
           p : in bit_vector(3 downto 0) := "0011";
           sel : in boolean := true;
           m : in integer range 0 to 2 := 1;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_cond_actuals is
    signal y1, y2 : integer range -64 to 63;
    signal w1, w2 : bit_vector(3 downto 0);
begin
    u1 : entity work.lrm_cond_actuals_add
        port map ( x => a when sel else b,
                   v => p when sel else not p,
                   y => y1, w => w1 );

    u2 : entity work.lrm_cond_actuals_add
        port map ( x => a when m = 0 else b when m = 1 else a + b,
                   v => "1000" when m = 2 else p,
                   y => y2, w => w2 );

    check_1 <= y1 = a + 1 when sel else y1 = b + 1;
    check_2 <= w1 = (p rol 1) when sel else w1 = ((not p) rol 1);
    check_3 <= y2 = a + 1 when m = 0 else
               y2 = b + 1 when m = 1 else
               y2 = a + b + 1;
    check_4 <= w2 = "0001" when m = 2 else w2 = (p rol 1);
end architecture;
