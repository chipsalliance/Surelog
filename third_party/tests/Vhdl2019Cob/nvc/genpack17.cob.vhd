-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/genpack17.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an entity whose generic is a GENERIC PACKAGE (`package p is
-- new work.adder generic map (<>)`) with a type generic and two generic
-- functions defaulted by box, its ports typed `p.t`; a component of that
-- entity with ONE input, bound by a CONFIGURATION DECLARATION that maps
-- both entity inputs to it (`port map (x => x, y => x, z => z)`).  The
-- design top is the configuration genpack17 of entity top.  The package
-- is instantiated with a positional generic map for integer and for
-- numeric_std unsigned (the upstream had real); the generic to_string,
-- used upstream only by a report, is kept in the generic list.  The
-- stimuli are `in` ports of top; each upstream assertion is a check_<n>
-- port, TRUE for every input.
package adder is
    generic (type t;
             function "+" (a, b : t) return t is <>;
             function to_string (x : t) return string is <>);
    function add (x, y : t) return t;
end package;

package body adder is
    function add (x, y : t) return t is
    begin
        return x + y;
    end function;
end package body;

entity sub is
    generic (
        package p is new work.adder generic map (<>) );
    port (
        x, y : in p.t;
        z : out p.t );
end entity;

architecture test of sub is
begin
    z <= p.add(x, y);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity top is
    port ( xi : in integer range -1000 to 1000 := 0;
           xu : in unsigned(7 downto 0) := (others => '0');
           zi_o : out integer;
           check_1, check_2 : out boolean );
end entity;

architecture test of top is
    subtype u8 is unsigned(7 downto 0);
    package u_adder is new work.adder generic map ( u8 );
    package int_adder is new work.adder generic map ( integer );

    component sub is
        generic (
            package p is new work.adder generic map (<>) );
        port (
            x : in p.t;
            z : out p.t );
    end component;

    signal xr, zr : u8;
    signal zi : integer;
begin
    xr <= xu;
    u1: sub generic map ( u_adder ) port map ( xr, zr );
    u2: sub generic map ( int_adder ) port map ( xi, zi );

    zi_o <= zi;
    check_1 <= zr = xu + xu;
    check_2 <= zi = 2 * xi;
end architecture;

configuration genpack17 of top is
    for test
        for all : sub use entity work.sub
            port map ( x => x, y => x, z => z );
        end for;
    end for;
end configuration;
