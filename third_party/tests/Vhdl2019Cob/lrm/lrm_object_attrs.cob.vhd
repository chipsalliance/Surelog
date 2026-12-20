-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 16.2.2, LCS-2016-018 / LCS-2016-012).
-- VHDL-2019: the attributes of a scalar TYPE applied to an OBJECT -- the
-- object's subtype stands for the prefix: s'high, s'low, s'left, s'right
-- and s'ascending of a signal of a range subtype and of a descending one,
-- e'pos(e), e'val(n), e'succ(e), e'pred(e), e'leftof(e), e'rightof(e) and
-- e'high of a signal of an enumeration type, and v'succ / v'pred of a
-- process variable.  The values come from `in` ports; each check_<n> port
-- is TRUE for every input.
entity lrm_object_attrs is
    port ( x : in integer range 3 to 12 := 5;
           k : in integer range 1 to 2 := 1;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of lrm_object_attrs is
    type state_t is (s_idle, s_load, s_run, s_done);
    subtype small_t is integer range 3 to 12;
    subtype down_t is integer range 20 downto 10;
    signal v : small_t;
    signal d : down_t;
    signal e : state_t := s_load;
begin
    v <= x;
    d <= x + 8;
    e <= state_t'val(k);

    -- bounds of the object's subtype
    check_1 <= v'high = 12 and v'low = 3 and v'left = 3 and v'right = 12
               and v'ascending;
    check_2 <= d'high = 20 and d'low = 10 and d'left = 20 and d'right = 10
               and not d'ascending;
    -- position attributes of an enumeration object
    check_3 <= e'pos(e) = k and e'val(k + 1) = state_t'succ(e)
               and e'succ(e) = state_t'val(k + 1)
               and e'pred(e) = state_t'val(k - 1)
               and e'high = s_done and e'low = s_idle;
    check_4 <= e'leftof(e) = state_t'val(k - 1)
               and e'rightof(e) = state_t'val(k + 1);

    process (x) is
        variable w : small_t := 3;
    begin
        w := x;
        -- 'succ / 'pred of an object prefix, inside its subtype's range
        if x < 12 then
            check_5 <= w'succ(w) = x + 1 and w'pred(w) = x - 1 and w'high = 12;
        else
            check_5 <= w'pred(w) = 11 and w'low = 3;
        end if;
    end process;
end architecture;
