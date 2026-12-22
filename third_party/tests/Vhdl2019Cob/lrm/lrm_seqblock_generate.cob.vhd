-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 10.16, 11.8, LCS-2016-007).
-- VHDL-2019: SEQUENTIAL BLOCK STATEMENTS in the processes of a FOR
-- GENERATE and of an IF GENERATE: a block constant computed from the
-- generate parameter, a block variable whose initial value reads it, a
-- nested block hiding that variable, and a block inside a case
-- alternative.  The data comes from `in` ports; each check_<n> port is
-- TRUE for every input.
entity lrm_seqblock_generate is
    generic ( EXTRA : boolean := true );
    port ( a : in integer range 0 to 255 := 40;
           op : in integer range 0 to 3 := 2;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_seqblock_generate is
    type ivec is array (0 to 3) of integer;
    signal r, s : ivec := (others => 0);
    signal e : integer := 0;

    function expect_s (a, i, op : integer) return integer is
    begin
        case op is
            when 0 => return a + i;
            when 1 => return a - i;
            when 2 => return a * (i + 1);
            when others => return i;
        end case;
    end function;
begin
    g : for i in 0 to 3 generate
        process (a, op) is
            variable acc : integer;
        begin
            acc := 0;
            block is
                constant k : integer := 10 * i;
                variable t : integer := k + 1;
            begin
                t := t + a;
                acc := t;
                block is
                    variable t : integer := i;
                begin
                    t := t * 2;
                    acc := acc + t;
                end block;
            end block;
            r(i) <= acc;
            case op is
                when 0 => block is variable u : integer := a; begin s(i) <= u + i; end block;
                when 1 => block is variable u : integer := i; begin s(i) <= a - u; end block;
                when 2 =>
                    block is
                        constant m : integer := i + 1;
                    begin
                        s(i) <= a * m;
                    end block;
                when others => s(i) <= i;
            end case;
        end process;
    end generate;

    gx : if EXTRA generate
        process (a) is
        begin
            block is
                variable v : integer := 1000;
            begin
                v := v - a;
                e <= v;
            end block;
        end process;
    end generate;

    check_1 <= r(0) = a + 1 and r(1) = a + 11 + 2 and r(3) = a + 31 + 6;
    check_2 <= s(0) = expect_s(a, 0, op) and s(2) = expect_s(a, 2, op)
               and s(3) = expect_s(a, 3, op);
    check_3 <= e = 1000 - a and r(2) = a + 25;
end architecture;
