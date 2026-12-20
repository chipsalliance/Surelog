-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 10.16, LCS-2016-061).
-- VHDL-2019: SEQUENTIAL BLOCK STATEMENTS in the body of a LOOP and in the
-- arms of an if statement of a process: the block's variables are
-- elaborated, with their initial values, each time the block is executed
-- -- once per iteration -- so a block variable that a previous iteration
-- incremented starts again from its initial value; a block constant
-- computed from the loop parameter; and a nested block hiding the outer
-- block's variable.  The data comes from `in` ports; each check_<n> port
-- is TRUE for every input.
entity lrm_seqblock_loop is
    port ( a : in integer range 0 to 100 := 6;
           b : in integer range 0 to 100 := 3;
           sel : in boolean := true;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_seqblock_loop is
    signal sum_o, last_o, pick_o, inner_o : integer;
begin
    process (a, b, sel) is
        variable acc : integer;
        variable last : integer;
        variable inner : integer;
    begin
        acc := 0;
        last := 0;
        inner := 0;
        for i in 1 to 4 loop
            block is
                constant step : integer := i * b;
                variable t : integer := 10;
            begin
                t := t + step;
                acc := acc + t;
                last := t;
                block is
                    variable t : integer := a;
                begin
                    t := t + i;
                    inner := inner + t;
                end block;
            end block;
        end loop;
        sum_o <= acc;
        last_o <= last;
        inner_o <= inner;
        if sel then
            block is
                variable u : integer := a * 2;
            begin
                u := u + 1;
                pick_o <= u;
            end block;
        else
            block is
                variable u : integer := b;
            begin
                pick_o <= u - 1;
            end block;
        end if;
    end process;

    check_1 <= sum_o = 40 + 10 * b;
    check_2 <= last_o = 10 + 4 * b;
    check_3 <= inner_o = 4 * a + 10;
    check_4 <= pick_o = 2 * a + 1 when sel else pick_o = b - 1;
end architecture;
