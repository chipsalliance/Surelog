-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1528.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a generic package whose generic list holds a type, a
-- GENERIC PACKAGE (`package parent is new work.parent_pkg generic map
-- (<>)`) and a generic function; an entity whose generic is itself a
-- package instance (`package child_pkg_instance is new work.child_pkg
-- generic map (<>)`) and whose PORT is typed through two levels of
-- package generics (`reg : out child_pkg_instance.parent.t`).  The
-- upstream left that port open and printed through the generic
-- to_string; here it stays open (nvc does not match its type with the
-- instance's integer), the entity also drives an output of type
-- child_pkg_instance.t from an `in` port through a package function
-- built on the generic function, and that function is checked.  Each
-- check_<n> port is TRUE for every input.
package parent_pkg is
    generic (
        type t;
    );
end package parent_pkg;

package child_pkg is
    generic (
        type t;
        package parent is new work.parent_pkg
            generic map (<>);
        pure function step(constant data : t) return t;
    );
    function twice(constant data : t) return t;
end package child_pkg;

package body child_pkg is
    function twice(constant data : t) return t is
    begin
        return step(step(data));
    end function twice;
end package body child_pkg;

entity dummy is
    generic (
        package child_pkg_instance is new work.child_pkg
            generic map (<>);
    );
    port (
        d   : in child_pkg_instance.t;
        o   : out child_pkg_instance.t;
        reg : out child_pkg_instance.parent.t
    );
end entity dummy;

architecture dummy of dummy is
begin
    o <= child_pkg_instance.twice(d);
    reg <= child_pkg_instance.twice(d);
end architecture dummy;

entity issue1528 is
    port ( d : in integer range -1000 to 1000 := 0;
           reg_o : out integer;
           check_1, check_2 : out boolean );
end entity;

architecture sim of issue1528 is
    function inc(constant data : integer) return integer is
    begin
        return data + 1;
    end function;

    package parent_pkg_integer is new work.parent_pkg
        generic map (
            t => integer
        );
    package child_pkg_integer is new work.child_pkg
        generic map (
            t      => parent_pkg_integer.t,
            parent => parent_pkg_integer,
            step   => inc
        );
    signal reg : integer;
begin
    inst : entity work.dummy
        generic map (
            child_pkg_instance => child_pkg_integer
        )
        port map (
            d   => d,
            o   => reg,
            reg => open
        );

    reg_o <= reg;
    check_1 <= reg = d + 2;
    check_2 <= child_pkg_integer.twice(parent_pkg_integer.t'(1)) = 3;
end architecture sim;
