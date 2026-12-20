-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.2.1, 10.13, LCS-2016-072b).
-- VHDL-2019: a function that KNOWS ITS RETURN VECTOR SIZE -- `function
-- spread (x : bit_vector) return r of bit_vector` builds its result over
-- r'range, the range of the call's TARGET -- called from a GENERIC PACKAGE
-- whose generic N sizes the targets, with a slice, a record element and
-- ascending and descending signals and variables as targets.  The data
-- comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: read_uhdm refuses spread's loop over r'range: the calls
-- whose targets are a slice (big(7 downto 3)) or a record element (p.lo,
-- p.hi) are bound by Surelog to the unconstrained function, not to a copy
-- constrained by the target (Surelog #4756).
package lrm_return_size_targets_g is
    generic ( N : positive );
    subtype word_t is bit_vector(N - 1 downto 0);
    type pair_t is record
        lo : word_t;
        hi : bit_vector(0 to N - 1);
    end record;
    -- each result bit i is x(i mod x'length), i counted from r'low
    function spread (x : bit_vector) return r of bit_vector;
end package;

package body lrm_return_size_targets_g is
    function spread (x : bit_vector) return r of bit_vector is
        variable v : r'subtype;
        alias xa : bit_vector(0 to x'length - 1) is x;
    begin
        for i in r'range loop
            v(i) := xa((i - r'low) mod x'length);
        end loop;
        return v;
    end function;
end package body;

package lrm_return_size_targets_4 is new work.lrm_return_size_targets_g generic map (N => 4);
package lrm_return_size_targets_6 is new work.lrm_return_size_targets_g generic map (N => 6);

entity lrm_return_size_targets is
    port ( x : in bit_vector(0 to 2) := "110";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_return_size_targets is
    use work.lrm_return_size_targets_4.all;
    signal w4 : word_t;
    signal w6 : work.lrm_return_size_targets_6.word_t;
    signal big : bit_vector(9 downto 0);
    signal p : pair_t;
    signal vlen : natural;
    signal vv : bit_vector(1 to 5);
begin
    w4 <= spread(x);
    w6 <= work.lrm_return_size_targets_6.spread(x);
    big(7 downto 3) <= spread(x);
    big(9 downto 8) <= "00";
    big(2 downto 0) <= "00" & x(0);
    p.lo <= spread(x(0 to 1));
    p.hi <= spread(x);

    process (x) is
        variable v : bit_vector(1 to 5);
    begin
        v := spread(x);
        vv <= v;
        vlen <= v'length;
    end process;

    check_1 <= w4 = x(0) & x(2) & x(1) & x(0) and w6'length = 6
               and w6 = x(2) & x(1) & x(0) & x(2) & x(1) & x(0);
    check_2 <= big(7 downto 3) = x(1) & x(0) & x(2) & x(1) & x(0);
    check_3 <= p.lo = x(1) & x(0) & x(1) & x(0) and p.hi = x & x(0);
    check_4 <= vlen = 5 and vv = x & x(0 to 1);
end architecture;
