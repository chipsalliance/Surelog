-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, 6.5.7.1, LCS-2016-045a).
-- VHDL-2019: ARRAY MODE VIEW ports (`view (ch_v) of ch_arr`) whose actuals
-- are SLICES of one array of records -- s(0 to 1) and s(2 to 4), the
-- unconstrained port taking each slice's index range, which a for generate
-- over p'range reads -- and a block whose port takes the array view's
-- 'converse (`view (ch_v'converse) of ch_arr`) over the whole array.  The
-- data comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: Surelog reports the core's `for i in p'range generate`,
-- whose port's actual is a slice of an array of records, as UH0701
-- Unsupported statement and drops it (Surelog #4758).
package lrm_view_slice_pkg is
    type ch_t is record
        v   : integer range 0 to 255;
        en  : boolean;
        o   : integer range 0 to 511;
    end record;
    type ch_arr is array (natural range <>) of ch_t;

    view ch_v of ch_t is
        v, en : in;
        o : out;
    end view;
end package;

use work.lrm_view_slice_pkg.all;

entity lrm_view_slice_core is
    generic ( ADD : natural := 0 );
    port ( p : view (ch_v) of ch_arr );
end entity;

architecture rtl of lrm_view_slice_core is
begin
    g : for i in p'range generate
        p(i).o <= p(i).v + ADD + i when p(i).en else 0;
    end generate;
end architecture;

use work.lrm_view_slice_pkg.all;

entity lrm_view_slice is
    port ( a : in integer range 0 to 255 := 20;
           m : in bit_vector(0 to 4) := "10110";
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_view_slice is
    signal s : ch_arr(0 to 4);

    function exp (a, i, add : natural; en : bit; k : natural) return natural is
    begin
        if en = '1' then return (a + i) mod 256 + add + k; else return 0; end if;
    end function;
begin
    drv : block
        port ( q : view (ch_v'converse) of ch_arr );
        port map ( q => s );
    begin
        g : for i in q'range generate
            q(i).v <= (a + i) mod 256;
            q(i).en <= m(i) = '1';
        end generate;
    end block;

    u1 : entity work.lrm_view_slice_core
        generic map (ADD => 100)
        port map (p => s(0 to 1));
    u2 : entity work.lrm_view_slice_core
        port map (p => s(2 to 4));

    check_1 <= s(0).o = exp(a, 0, 100, m(0), 0) and s(1).o = exp(a, 1, 100, m(1), 1);
    check_2 <= s(2).o = exp(a, 2, 0, m(2), 2) and s(3).o = exp(a, 3, 0, m(3), 3)
               and s(4).o = exp(a, 4, 0, m(4), 4);
    check_3 <= s(3).en = (m(3) = '1') and s(4).v = (a + 4) mod 256;
end architecture;
