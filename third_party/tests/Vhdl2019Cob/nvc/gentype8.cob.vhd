-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gentype8.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an entity with a TYPE generic and a generic operator
-- defaulted by box, instantiated through a COMPONENT whose ports have
-- other names: a configuration specification (`for all : sub use entity
-- work.sub port map (x => cx, y => cx, z => cz)`) binds the component
-- ports to the entity ports, so z = cx + cx.  The generic map is
-- positional (`generic map (integer)`); the upstream real instance is
-- replaced by numeric_std unsigned.  The stimuli are `in` ports; each
-- upstream assertion is a check_<n> port, TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sub is
    generic (
        type t;
        function "+" (a, b : t) return t is <> );
    port (
        x, y : in t;
        z : out t );
end entity;

architecture test of sub is
begin
    z <= x + y;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity gentype8 is
    port ( xi : in integer range -1000 to 1000 := 0;
           xu : in unsigned(7 downto 0) := (others => '0');
           zi_o : out integer;
           check_1, check_2 : out boolean );
end entity;

architecture test of gentype8 is
    component sub is
        generic (
            type t;
            function "+" (a, b : t) return t is <> );
        port (
            cx : in t;
            cz : out t );
    end component;

    subtype u8 is unsigned(7 downto 0);
    signal xr, zr : u8;
    signal zi : integer;

    for all : sub use entity work.sub
        port map ( x => cx, y => cx, z => cz );
begin
    xr <= xu;
    u1: sub generic map ( u8 ) port map ( xr, zr );
    u2: sub generic map ( integer ) port map ( xi, zi );

    zi_o <= zi;
    check_1 <= zr = xu + xu;
    check_2 <= zi = 2 * xi;
end architecture;
