-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/open1.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a port associated element by element in which some
-- elements are associated with `open` (i0(4) => open, o0(0) => open) and
-- one is not associated at all (i0(1)): those input elements take the
-- port's default value ('L').  The sub-entity copies i0 to an added
-- output; the top drives the associated elements from `in` ports, and
-- each upstream assertion is a check_<n> port, TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;

entity sub is
    port ( i0 : in std_logic_vector(4 downto 0) := "LLLLL";
           o0 : out std_logic_vector(1 downto 0);
           i0_copy : out std_logic_vector(4 downto 0) );
end entity;

architecture test of sub is
begin
    i0_copy <= i0;
    o0 <= (i0(3) xor i0(0), i0(2));
end architecture;


library ieee;
use ieee.std_logic_1164.all;

entity open1 is
    port ( xa : in std_logic_vector(1 downto 0) := "00";
           c  : out std_logic_vector(4 downto 0);
           check_1, check_2 : out boolean );
end entity;

architecture test of open1 is
    signal x : std_logic_vector(1 downto 0);
    signal cp : std_logic_vector(4 downto 0);
    signal o1 : std_logic;
begin

    u: entity work.sub
        port map (
            i0(4) => open,
            i0(3 downto 2) => x,
            i0(0) => '1',
            o0(1) => o1,
            o0(0) => open,
            i0_copy => cp );

    x <= xa;
    c <= cp;

    -- the open and unassociated elements keep the default 'L'
    check_1 <= cp(4) = 'L' and cp(1) = 'L' and cp(0) = '1'
               and cp(3 downto 2) = xa;
    check_2 <= o1 = (xa(1) xor '1');

end architecture;
