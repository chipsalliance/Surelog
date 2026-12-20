-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LCS-2016-018 with LCS-2016-086).
-- VHDL-2019: ports declared from the ATTRIBUTES OF AN EARLIER PORT of the
-- same interface list -- `i : in a'index` (the index subtype of the array
-- port a), `e : out a'element` (its element subtype), `f : out r.a'subtype`
-- and `g : out r.b'subtype` (the subtypes of the elements of a record
-- port) and `w : out a'element'subtype` -- on an entity instantiated
-- twice, with a bit_vector and with a record of a std_logic_vector.  The
-- data comes from `in` ports; each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 and check_4 are not proven on read_uhdm's
-- netlist: the record aggregate actual (a => s, b => n) is packed at its
-- actuals' widths and resized to the port as one vector (uhdm2rtlil #2331).
library ieee;
use ieee.std_logic_1164.all;

package lrm_iface_element_pkg is
    type rec_t is record
        a : std_logic_vector(3 downto 0);
        b : integer range 0 to 15;
    end record;
end package;

library ieee;
use ieee.std_logic_1164.all;

entity lrm_iface_element_sel is
    port ( a : in bit_vector(7 downto 0);
           i : in a'index;
           e : out a'element;
           j : out a'index );
end entity;

architecture rtl of lrm_iface_element_sel is
begin
    e <= a(i);
    j <= a'high - i;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.lrm_iface_element_pkg.all;

entity lrm_iface_element_rec is
    port ( r : in rec_t;
           f : out r.a'subtype;
           g : out r.b'subtype;
           w : out r.a'element );
end entity;

architecture rtl of lrm_iface_element_rec is
begin
    f <= not r.a;
    g <= 15 - r.b;
    w <= r.a(r.a'low);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.lrm_iface_element_pkg.all;

entity lrm_iface_element is
    port ( a : in bit_vector(7 downto 0) := "10100101";
           i : in natural range 0 to 7 := 2;
           s : in std_logic_vector(3 downto 0) := "0110";
           n : in integer range 0 to 15 := 4;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_iface_element is
    signal e : bit;
    signal j : natural;
    signal f : std_logic_vector(3 downto 0);
    signal g : integer range 0 to 15;
    signal w : std_logic;
begin
    u1 : entity work.lrm_iface_element_sel
        port map (a => a, i => i, e => e, j => j);

    u2 : entity work.lrm_iface_element_rec
        port map (r => (a => s, b => n), f => f, g => g, w => w);

    check_1 <= e = a(i);
    check_2 <= j = 7 - i;
    check_3 <= f = not s and f'length = 4;
    check_4 <= g = 15 - n and w = s(0);
end architecture;
