-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 10.16, LCS-2016-007).
-- VHDL-2019: SEQUENTIAL BLOCK statements inside SUBPROGRAM bodies -- a
-- labelled block in a function, declaring a variable from the formal that
-- shadows nothing and returning from inside the block, an unlabelled block
-- in a procedure writing its `out` formal, and NESTED blocks inside a loop
-- of a function, the inner one hiding the outer one's variable.  The data
-- comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_3 are not proven on read_uhdm's
-- netlist: the block variables of scale and of tri, read but never
-- written, do not take their initial values (uhdm2rtlil #2328; tri's loop
-- bounded by its formal k, #2332, is unrolled now).
entity lrm_seqblock_subprog is
    port ( x : in integer range -50 to 50 := 4;
           n : in natural range 0 to 6 := 3;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_seqblock_subprog is
    -- impure: nvc 1.23.1 treats a block variable read in a pure function as
    -- a reference to an outer object
    impure function scale (a : integer) return integer is
    begin
        blk : block is
            variable t : integer := a * 3;
        begin
            return t + 1;
        end block blk;
    end function;

    procedure split (a : in integer; hi, lo : out integer) is
    begin
        block
            constant h : integer := a / 4;
        begin
            hi := h;
            lo := a - h * 4;
        end block;
    end procedure;

    impure function tri (k : natural) return integer is
        variable acc : integer := 0;
    begin
        for i in 1 to k loop
            outer : block is
                variable v : integer := i;
            begin
                inner : block is
                    variable v : integer := 10 * i;  -- hides outer.v
                begin
                    acc := acc + v;
                end block inner;
                acc := acc + v;
            end block outer;
        end loop;
        return acc;
    end function;
begin
    check_1 <= scale(x) = 3 * x + 1;

    process (x) is
        variable h, l : integer;
    begin
        split(x, h, l);
        check_2 <= h * 4 + l = x and h = x / 4;
    end process;

    check_3 <= tri(n) = 11 * n * (n + 1) / 2;
end architecture;
