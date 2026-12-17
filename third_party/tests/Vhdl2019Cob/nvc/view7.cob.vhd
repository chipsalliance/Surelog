-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/view7.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: 'converse applied recursively to a NESTED mode view declared
-- in a GENERIC package (instantiated with n => 8), a view port associated
-- element by element (p.x => x, p.inner => inner), and an element of the
-- converse view port mapped to an entity's `out` port.  The signal the
-- test drove is an `in` port and each upstream assertion is a check_<n>
-- port that is TRUE for every input value.
library ieee;
use ieee.std_logic_1164.all;
package test_pack_generic is
    generic (
        n: integer;
    );

    type inner_rec_t is record
        a : natural;
        b : natural;
    end record;

    type outer_rec_t is record
        x : natural;
        y: std_logic_vector(n-1 downto 0);
        inner : inner_rec_t;
    end record;

    view inner_view of inner_rec_t is
        a : in;
        b : out;
    end view;
    alias converse_inner_view is inner_view'converse;

    view outer_view of outer_rec_t is
        x, y : in;
        inner : view inner_view;
    end view;
    alias converse_outer_view is outer_view'converse;
end package;

package test_pack is new work.test_pack_generic generic map (n => 8);

entity foo is
    port (
        x: in natural;
        a: out natural;
        b: in natural;
    );
end entity;
architecture test of foo is
begin
    a <= b + 1;
end architecture;

use work.test_pack.all;
use work.foo;

entity baz is
    port (
        p : view converse_outer_view
    );
end entity;
architecture test of baz is
begin
    inst2: entity foo port map(
        x => p.x,
        a => p.inner.a, -- p.inner.a should resolve to an out
        b => p.inner.b
    );
end architecture;

use work.test_pack.all;
use work.baz;

entity view7 is
    port ( b_i : in natural range 0 to 1023 := 5;
           inner_o : out inner_rec_t;
           x_o : out natural;
           check_1, check_2 : out boolean );
end entity;
architecture test of view7 is
    signal x: natural := 1;
    signal inner: inner_rec_t := ( a => 2, b => 3 );
begin
    inner.b <= b_i;
    inst: entity baz port map(
        p.x => x,
        p.inner => inner
    );
    inner_o <= inner;
    x_o <= x;
    check_1 <= inner.a = b_i + 1;
    -- the upstream value: inner.a = 6 after inner.b <= 5
    check_2 <= inner.a = 6 when b_i = 5 else true;
end architecture;
