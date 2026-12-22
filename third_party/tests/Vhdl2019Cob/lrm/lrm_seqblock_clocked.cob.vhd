-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 10.16, LCS-2016-007).
-- VHDL-2019: SEQUENTIAL BLOCK STATEMENTS in a CLOCKED process: each rising
-- edge elaborates the blocks again, so a block variable starts from its
-- initial value on every edge (no register), a nested block's variable
-- hides the outer one, and a block constant reads the process variable --
-- while the PROCESS variable, written in a block after it is read, keeps
-- its value from one edge to the next (a register).  The data comes from
-- `in` ports; each check_<n> port is TRUE for every input sequence: the
-- checks compare registered results with registered copies of the inputs,
-- and hold before the first edge.
entity lrm_seqblock_clocked is
    port ( clk : in bit := '0';
           a : in integer range 0 to 255 := 12;
           b : in integer range 0 to 255 := 5;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_seqblock_clocked is
    signal r1 : integer range 0 to 511 := 0;
    signal r2 : integer range 0 to 1023 := 0;
    signal r3, r4 : integer range 0 to 511 := 0;
    signal aq, ap, bq : integer range 0 to 255 := 0;
    signal v : boolean := false;
begin
    process (clk) is
        variable last : integer range 0 to 255 := 0;
    begin
        if rising_edge(clk) then
            block is
                variable t : integer range 0 to 511 := 7;
                constant prev : integer := last;
            begin
                t := t + a;
                r1 <= t;
                block is
                    variable t : integer range 0 to 1023 := 100;
                begin
                    t := t + 3 * b;
                    r2 <= t;
                end block;
                r3 <= last;
                r4 <= prev + b;
                last := a;
            end block;
            aq <= a;
            ap <= aq;
            bq <= b;
            v <= true;
        end if;
    end process;

    check_1 <= not v or r1 = 7 + aq;
    check_2 <= not v or r2 = 100 + 3 * bq;
    check_3 <= r3 = ap;
    check_4 <= not v or r4 = ap + bq;
end architecture;
