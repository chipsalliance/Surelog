-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 16.2.3, LCS-2016-099).
-- VHDL-2019: a GENERIC of a RANGE RECORD type -- `R : integer'range'record`,
-- defaulted from a range record aggregate (left, right, direction) and set
-- from `natural'range'value`-style aggregates and from the 'range'value of
-- a constant array -- whose fields bound a loop, size a port (`v : in
-- bit_vector(R.left to R.right)`) and are compared with the direction
-- literals.  The data comes from `in` ports; each check_<n> port is TRUE
-- for every input.
entity lrm_range_record_generic_core is
    generic ( R : integer'range'record :=
                  (left => 1, right => 4, direction => ascending) );
    port ( k : in integer range 0 to 15;
           v : in bit_vector(R.left to R.right);
           s : out integer;
           c : out natural;
           up : out boolean );
end entity;

architecture rtl of lrm_range_record_generic_core is
begin
    process (k, v) is
        variable acc : integer;
        variable n : natural;
    begin
        acc := 0;
        n := 0;
        for i in R.left to R.right loop
            acc := acc + i * k;
            if v(i) = '1' then
                n := n + 1;
            end if;
        end loop;
        s <= acc;
        c <= n;
    end process;
    up <= R.direction = ascending;
end architecture;

entity lrm_range_record_generic is
    port ( k : in integer range 0 to 15 := 2;
           v4 : in bit_vector(1 to 4) := "1011";
           v3 : in bit_vector(0 to 2) := "110";
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_range_record_generic is
    type arr_t is array (natural range <>) of integer;
    constant tbl : arr_t(0 to 2) := (5, 6, 7);
    signal s1, s2 : integer;
    signal c1, c2 : natural;
    signal up1, up2 : boolean;

    function ones (b : bit_vector) return natural is
        variable n : natural := 0;
    begin
        for i in b'range loop
            if b(i) = '1' then n := n + 1; end if;
        end loop;
        return n;
    end function;
begin
    u1 : entity work.lrm_range_record_generic_core
        port map (k => k, v => v4, s => s1, c => c1, up => up1);

    u2 : entity work.lrm_range_record_generic_core
        generic map (R => tbl'range'value)
        port map (k => k, v => v3, s => s2, c => c2, up => up2);

    check_1 <= s1 = 10 * k and s2 = 3 * k;
    check_2 <= c1 = ones(v4) and c2 = ones(v3);
    check_3 <= up1 and up2;
end architecture;
