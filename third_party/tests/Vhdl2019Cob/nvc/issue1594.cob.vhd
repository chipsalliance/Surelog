-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/issue1594.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: MODE VIEWS declared in a GENERIC PACKAGE over CONSTRAINED
-- subtypes of a record with an unconstrained element -- `view ... of
-- aStream(data(g_data_width - 1 downto 0))`, a view of a named subtype of
-- it, and one with a fixed width -- used as the ports of entities that
-- take the package instance as a generic (`package g_cfg_pkg is new
-- work.cfg_pkg generic map (<>)`).  The entities, which upstream only
-- drove ready to '0', drive it with the parity of the data; the data comes
-- from `in` ports, and each check_<n> port is TRUE for every input.
package cfg_pkg is

    generic (
        g_data_width : positive
    );

    constant c_fixed_width : positive := 16;

    type aStream is record
        data  : bit_vector;
        ready : bit;
    end record;

    view aSinkGenericBroken of aStream(data(g_data_width - 1 downto 0)) is
        data  : in;
        ready : out;
    end view;

    subtype aStreamSubtype is aStream(data(g_data_width-1 downto 0));
    view aSinkGenericWorking of aStreamSubtype is
        data  : in;
        ready : out;
    end view;

    view aSinkConstant of aStream(data(c_fixed_width - 1 downto 0)) is
        data  : in;
        ready : out;
    end view;

end package cfg_pkg;

entity unit_ok is
    generic (
        package g_cfg_pkg is new work.cfg_pkg generic map (<>)
    );
    port (
        s_axis : view g_cfg_pkg.aSinkConstant
    );
end entity unit_ok;

architecture rtl of unit_ok is
begin

    s_axis.ready <= xor s_axis.data;

end architecture rtl;

entity unit_crash is
    generic (
        package g_cfg_pkg is new work.cfg_pkg generic map (<>)
    );
    port (
        s_axis : view g_cfg_pkg.aSinkGenericBroken
    );
end entity unit_crash;

architecture rtl of unit_crash is
begin

    s_axis.ready <= xor s_axis.data;

end architecture rtl;

entity unit_working is
    generic (
        package g_cfg_pkg is new work.cfg_pkg generic map (<>)
    );
    port (
        s_axis : view g_cfg_pkg.aSinkGenericWorking
    );
end entity unit_working;

architecture rtl of unit_working is
begin

    s_axis.ready <= not (xor s_axis.data);

end architecture rtl;

package cfg8 is new work.cfg_pkg generic map (g_data_width => 8);

use work.cfg8;

entity issue1594 is
  port ( d8 : in bit_vector(7 downto 0) := x"00";
         d16 : in bit_vector(15 downto 0) := x"0000";
         check_1, check_2, check_3 : out boolean );
end entity;

architecture rtl of issue1594 is
    signal s1 : cfg8.aStream(data(7 downto 0));
    signal s2 : cfg8.aStreamSubtype;
    signal s3 : cfg8.aStream(data(15 downto 0));
begin
    s1.data <= d8;
    s2.data <= d8;
    s3.data <= d16;
    u1: entity work.unit_crash generic map (g_cfg_pkg => cfg8) port map (s_axis => s1);
    u2: entity work.unit_working generic map (g_cfg_pkg => cfg8) port map (s_axis => s2);
    u3: entity work.unit_ok generic map (g_cfg_pkg => cfg8) port map (s_axis => s3);
    check_1 <= s1.ready = xor d8;
    check_2 <= s2.ready = not (xor d8);
    check_3 <= s3.ready = xor d16;
end architecture;
