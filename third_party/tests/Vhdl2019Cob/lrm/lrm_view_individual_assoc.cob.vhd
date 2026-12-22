-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, 6.5.7.1, LCS-2016-045a).
-- VHDL-2019: a MODE VIEW port associated INDIVIDUALLY, element by element
-- (`p.req => r, p.data => d, p.ack => k, p.res => o`), with signals that
-- are not of the record type, next to an instance whose view port takes
-- the whole record and one whose actual mixes the two (a record signal's
-- elements through individual association).  The core reads the view's in
-- elements and drives its out elements.  The data comes from `in` ports;
-- each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: u1's
-- view port, associated element by element with plain signals, drives its
-- in elements back and leaves k1 / o1 undriven (uhdm2rtlil #2397).
package lrm_view_individual_assoc_pkg is
    type req_t is record
        req  : boolean;
        data : integer range 0 to 255;
        ack  : boolean;
        res  : integer range 0 to 511;
    end record;

    view req_v of req_t is
        req, data : in;
        ack, res : out;
    end view;
end package;

use work.lrm_view_individual_assoc_pkg.all;

entity lrm_view_individual_assoc_core is
    generic ( K : natural := 1 );
    port ( p : view req_v );
end entity;

architecture rtl of lrm_view_individual_assoc_core is
begin
    p.ack <= p.req;
    p.res <= p.data * K when p.req else 0;
end architecture;

use work.lrm_view_individual_assoc_pkg.all;

entity lrm_view_individual_assoc is
    port ( a : in integer range 0 to 255 := 90;
           e : in bit_vector(0 to 2) := "101";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_view_individual_assoc is
    signal r1 : boolean;
    signal d1 : integer range 0 to 255;
    signal k1 : boolean;
    signal o1 : integer range 0 to 511;
    signal s2, s3 : req_t;

    function gated (x : natural; en : bit) return natural is
    begin
        if en = '1' then return x; end if;
        return 0;
    end function;
begin
    r1 <= e(0) = '1';
    d1 <= a;
    u1 : entity work.lrm_view_individual_assoc_core
        generic map (K => 2)
        port map (p.req => r1, p.data => d1, p.ack => k1, p.res => o1);

    s2.req <= e(1) = '1';
    s2.data <= 255 - a;
    u2 : entity work.lrm_view_individual_assoc_core port map (p => s2);

    s3.req <= e(2) = '1';
    s3.data <= a / 2;
    u3 : entity work.lrm_view_individual_assoc_core
        port map (p.req => s3.req, p.data => s3.data, p.ack => s3.ack, p.res => s3.res);

    check_1 <= k1 = (e(0) = '1') and o1 = gated(2 * a, e(0));
    check_2 <= s2.ack = (e(1) = '1') and s2.res = gated(255 - a, e(1));
    check_3 <= s3.ack = (e(2) = '1') and s3.res = gated(a / 2, e(2));
    check_4 <= o1 + s2.res + s3.res <= 3 * 255;
end architecture;
