-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_45a.vhd and test/parse/view1.vhd (nvc,
-- GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-045a): MODE VIEWS declared with the forms the
-- upstream accepted -- a record with a NULL-RANGE element (d : bit_vector(0
-- to -1)); an alias of a view and the 'converse of that alias (`alias a2
-- is master1; alias a3 is a2'converse`); ports `view slave of rec_t` and
-- `view (slave) of rec_array_t(1 to 3)` naming the record type; an outer
-- view whose element is itself a view (`r : view master1`) and one whose
-- array element is an array view (`s : view (master1)`, declared only:
-- nvc 1.23.1 reports multiple sources on a port of it); a component port
-- `view master1`; and a procedure whose signal formal is `view slave of
-- rec_t`.  The upstream entities were empty or only asserted; here the
-- master sides compute each record's c from its a, the data comes from
-- `in` ports, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: writes
-- to the elements of an array mode-view port are not rebased on its index
-- range 1 to 3 (uhdm2rtlil #2184).
package pack is
    type rec_t is record
        a : bit_vector(3 downto 0);
        c : bit_vector(3 downto 0);
        d : bit_vector(0 to -1);
    end record;

    type rec_array_t is array (natural range <>) of rec_t;

    view master1 of rec_t is
        a : in;
        c : out;
        d : in;
    end view;

    alias slave is master1'converse;
    alias a2 is master1;
    alias a3 is a2'converse;

    type outer_rec_t is record
        r : rec_t;
        s : rec_array_t(0 to 1);
    end record;

    view outer_master1 of outer_rec_t is
        r : view master1;
        s : in;
    end view;

    view outer_master4 of outer_rec_t is
        r : in;
        s : view (master1);
    end view;

    procedure drive (signal x : view slave of rec_t; v : bit_vector(3 downto 0));
end package;

package body pack is
    procedure drive (signal x : view slave of rec_t; v : bit_vector(3 downto 0)) is
    begin
        x.a <= v;
    end procedure;
end package body;

use work.pack.all;

-- Master side: c is a rotated by k.
entity m1 is
    generic ( k : natural );
    port ( m : view master1 of rec_t );
end entity;

architecture test of m1 is
begin
    m.c <= m.a rol k;
end architecture;

use work.pack.all;

-- Master side of an array: c(i) is a(i) xor the index.
entity marr is
    port ( m : view (a2) of rec_array_t(1 to 3) );
end entity;

architecture test of marr is
    function nib (i : natural) return bit_vector is
        variable r : bit_vector(3 downto 0) := "0000";
    begin
        for b in 0 to 3 loop
            if (i / 2 ** b) mod 2 = 1 then
                r(b) := '1';
            end if;
        end loop;
        return r;
    end function;
begin
    g: for i in 1 to 3 generate
        m(i).c <= m(i).a xor nib(i);
    end generate;
end architecture;

use work.pack.all;

-- Slave side: drives a, reads c back.
entity sub is
    port ( x, y : in bit_vector(3 downto 0);
           r : view slave of rec_t;
           a : view (a3) of rec_array_t(1 to 3);
           rc : out bit_vector(3 downto 0);
           ac : out bit_vector(11 downto 0) );
end entity;

architecture test of sub is
begin
    p1: process (x) is
    begin
        drive(r, x);
    end process;
    a(1).a <= y;
    a(2).a <= not y;
    a(3).a <= x and y;
    rc <= r.c;
    ac <= a(1).c & a(2).c & a(3).c;
end architecture;

use work.pack.all;

-- An outer view: o1.r is mastered here (a view element).
entity outer is
    port ( o1 : view outer_master1;
           sum1 : out bit_vector(3 downto 0) );
end entity;

architecture test of outer is
    component m1c is
        generic ( k : natural );
        port ( m : view master1 );
    end component;
    for all : m1c use entity work.m1;
begin
    u: component m1c generic map ( k => 1 ) port map ( m => o1.r );
    sum1 <= o1.s(0).a xor o1.s(1).a;
end architecture;

use work.pack.all;

entity lcs2016_45a is
    port ( x, y : in bit_vector(3 downto 0) := "0000";
           rc_o : out bit_vector(3 downto 0);
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lcs2016_45a is
    signal r : rec_t;
    signal arr : rec_array_t(1 to 3);
    signal rc : bit_vector(3 downto 0);
    signal ac : bit_vector(11 downto 0);
    signal o1 : outer_rec_t;
    signal sum1 : bit_vector(3 downto 0);
begin
    us: entity work.sub port map ( x, y, r, arr, rc, ac );
    um: entity work.m1 generic map ( k => 2 ) port map ( r );
    ua: entity work.marr port map ( arr );

    o1.r.a <= x;
    o1.s(0).a <= x; o1.s(0).c <= y;
    o1.s(1).a <= y; o1.s(1).c <= x;
    uo: entity work.outer port map ( o1, sum1 );

    rc_o <= rc;
    check_1 <= rc = (x rol 2) and r.a = x;
    check_2 <= ac = ((y xor "0001") & ((not y) xor "0010") & ((x and y) xor "0011"));
    check_3 <= o1.r.c = (x rol 1) and sum1 = (x xor y);
end architecture;
