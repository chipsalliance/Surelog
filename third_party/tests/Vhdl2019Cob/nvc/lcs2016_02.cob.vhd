-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_02.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-002): IMPURE FUNCTIONS whose formals are of the
-- VARIABLE class, of mode `in` and of mode `inout` -- the function updates
-- its actual variables as a procedure would, and returns a value.  The
-- upstream declared them in a package over an access type; here they are
-- over integers and declared in a package with a body, and the values come
-- from `in` ports.  Each check_<n> port is TRUE for every input.
package pack is
    impure function func1 (variable x : inout integer) return integer;
    impure function func3 (variable x : in integer) return integer;
    impure function swap_sum (variable p, q : inout integer) return integer;
end package;

package body pack is
    impure function func1 (variable x : inout integer) return integer is
        variable old : integer;
    begin
        old := x;
        x := x + 1;
        return old;
    end function;

    impure function func3 (variable x : in integer) return integer is
    begin
        return x * 2;
    end function;

    impure function swap_sum (variable p, q : inout integer) return integer is
        variable t : integer;
    begin
        t := p;
        p := q;
        q := t;
        return p - q;
    end function;
end package body;

use work.pack.all;

entity lcs2016_02 is
    port ( a : in integer range -1000 to 1000 := 0;
           b : in integer range -1000 to 1000 := 0;
           y_o : out integer;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lcs2016_02 is
begin
    process (a, b) is
        variable v, w, r1, r2, r3 : integer;
    begin
        v := a;
        r1 := func1(v);                 -- r1 = a, v = a + 1
        check_1 <= r1 = a and v = a + 1;
        r2 := func3(v);                 -- reads the updated v
        check_2 <= r2 = 2 * a + 2;
        v := a;
        w := b;
        r3 := swap_sum(v, w);           -- swaps, returns b - a
        check_3 <= v = b and w = a and r3 = b - a;
        y_o <= r1 + r2 + r3;
    end process;
end architecture;
