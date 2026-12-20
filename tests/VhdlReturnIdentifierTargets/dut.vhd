-- VHDL-2019 return identifiers (LCS-2016-072b, #4756): a call of a
-- function that knows its return vector size takes the subtype of its
-- target -- a whole signal, a slice, a record element, and a variable's
-- slice and record element (LRM 4.2.1, 10.13).  Every check is TRUE.
entity top5 is
    port ( x : in bit;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;
architecture a of top5 is
    function fill (b : bit) return r of bit_vector is
        variable v : r'subtype;
    begin
        for i in r'range loop
            v(i) := b;
        end loop;
        return v;
    end function;
    type rec_t is record
        lo : bit_vector(2 downto 0);
    end record;
    signal f : bit_vector(3 downto 0);
    signal big : bit_vector(7 downto 0);
    signal p : rec_t;
begin
    f <= fill(x);
    big(6 downto 2) <= fill(x);
    big(7) <= '0';
    big(1 downto 0) <= "00";
    p.lo <= fill(x);
    process (x) is
        variable v : bit_vector(0 to 5);
        variable q : rec_t;
    begin
        v := (others => '0');
        v(1 to 4) := fill(x);
        q.lo := fill(not x);
        check_4 <= v = ('0', x, x, x, x, '0') and q.lo = (not x) & (not x) & (not x);
    end process;
    check_1 <= f = (3 downto 0 => x);
    check_2 <= big(6 downto 2) = (6 downto 2 => x);
    check_3 <= p.lo = (2 downto 0 => x);
end architecture;
