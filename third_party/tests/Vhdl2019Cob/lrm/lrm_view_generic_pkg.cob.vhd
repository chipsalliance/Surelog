-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, 4.9, LCS-2016-045a).
-- VHDL-2019: a MODE VIEW declared in a GENERIC PACKAGE -- `generic (W :
-- positive)`, a record whose elements are W bits wide and a view of it --
-- the package instantiated at two widths, each instance's view used at the
-- ports of an entity that uses that instance (`port ( p : view
-- narrow.stream_v )`), and the instance's 'converse view driving it from a
-- block.  The data comes from `in` ports; each check_<n> port is TRUE for
-- every input.
package lrm_view_generic_pkg_g is
    generic ( W : positive );
    type stream_t is record
        data  : bit_vector(W - 1 downto 0);
        valid : bit;
        inv   : bit_vector(W - 1 downto 0);
        par   : bit;
    end record;
    view stream_v of stream_t is
        data, valid : in;
        inv, par : out;
    end view;
end package;

package lrm_view_generic_pkg_n is new work.lrm_view_generic_pkg_g generic map (W => 4);
package lrm_view_generic_pkg_w is new work.lrm_view_generic_pkg_g generic map (W => 12);

use work.lrm_view_generic_pkg_n.all;

entity lrm_view_generic_pkg_nu is
    port ( p : view stream_v );
end entity;

architecture rtl of lrm_view_generic_pkg_nu is
begin
    p.inv <= not p.data when p.valid = '1' else (others => '0');
    p.par <= xor p.data;
end architecture;

use work.lrm_view_generic_pkg_w.all;

entity lrm_view_generic_pkg_wu is
    port ( p : view stream_v );
end entity;

architecture rtl of lrm_view_generic_pkg_wu is
begin
    p.inv <= not p.data when p.valid = '1' else (others => '0');
    p.par <= xor p.data;
end architecture;

entity lrm_view_generic_pkg is
    port ( d : in bit_vector(11 downto 0) := x"A53";
           v : in bit := '1';
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_view_generic_pkg is
    signal sn : work.lrm_view_generic_pkg_n.stream_t;
    signal sw : work.lrm_view_generic_pkg_w.stream_t;
begin
    drv : block
        port ( qn : view work.lrm_view_generic_pkg_n.stream_v'converse;
               qw : view work.lrm_view_generic_pkg_w.stream_v'converse );
        port map ( qn => sn, qw => sw );
    begin
        qn.data <= d(3 downto 0);
        qn.valid <= v;
        qw.data <= d;
        qw.valid <= not v;
    end block;

    un : entity work.lrm_view_generic_pkg_nu port map (p => sn);
    uw : entity work.lrm_view_generic_pkg_wu port map (p => sw);

    check_1 <= sn.data'length = 4 and sw.data'length = 12;
    check_2 <= (sn.inv = not d(3 downto 0) and sw.inv = x"000") when v = '1'
               else (sn.inv = "0000" and sw.inv = not d);
    check_3 <= sn.par = xor d(3 downto 0) and sw.par = xor d;
end architecture;
