-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 5.3.3, a record type with no element).
-- VHDL-2019: an EMPTY RECORD type (`record end record`) -- as an element
-- of a record carried through a port, as the type of an unused port and of
-- a function formal, and compared with `=` -- beside the other elements,
-- which keep their values and widths.  The data comes from `in` ports;
-- each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: the
-- signed record field b.val passed as scale's integer actual is
-- zero-extended (uhdm2rtlil #2356).
package lrm_empty_record_pkg is
    type empty_t is record
    end record;
    type pkt_t is record
        tag  : natural range 0 to 15;
        none : empty_t;
        val  : integer range -127 to 127;
    end record;
    function scale (e : empty_t; v : integer) return integer;
end package;

package body lrm_empty_record_pkg is
    function scale (e : empty_t; v : integer) return integer is
    begin
        return 3 * v;
    end function;
end package body;

use work.lrm_empty_record_pkg.all;

entity lrm_empty_record_core is
    port ( i : in pkt_t;
           side : in empty_t;
           o : out pkt_t );
end entity;

architecture rtl of lrm_empty_record_core is
begin
    process (i, side) is
        variable t : pkt_t;
    begin
        t := i;
        t.tag := (i.tag + 1) mod 16;
        t.val := -i.val;
        o <= t;
    end process;
end architecture;

use work.lrm_empty_record_pkg.all;

entity lrm_empty_record is
    port ( t : in natural range 0 to 15 := 4;
           v : in integer range -127 to 127 := -9;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_empty_record is
    signal a, b : pkt_t;
    signal e1, e2 : empty_t;
begin
    process (t, v) is
        variable p : pkt_t;
    begin
        p.tag := t;
        p.val := v;
        a <= p;
    end process;

    u : entity work.lrm_empty_record_core port map (i => a, side => e1, o => b);

    check_1 <= b.tag = (t + 1) mod 16 and b.val = -v;
    check_2 <= b.none = a.none and e1 = e2;
    check_3 <= scale(b.none, b.val) = -3 * v;
end architecture;
