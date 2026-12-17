-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1624.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a record whose element is an array of UNCONSTRAINED signed
-- (array_of_signed), constrained at the PORT by a generic
-- (interlaced_signal(data(0 to in_lanes - 1)(31 downto 0))), read per lane
-- in a for generate.  The sub-entity keeps the upstream body; a new top
-- instantiates it with in_lanes => 3 from `in` ports and observes
-- level_main through an added output.  check_<n> is TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package issue1624_pkg is
    type array_of_signed is array (integer range <>) of signed;

    type interlaced_signal is record
        data  : array_of_signed;
        valid : std_logic;
    end record;
end package;

library ieee;
use ieee.std_logic_1164.all;

use work.issue1624_pkg.all;

entity issue1624_sub is
    generic (
        in_lanes : integer := 1
    );
    port (
        clk     : in std_logic;
        data_in : in interlaced_signal(data(0 to in_lanes - 1)(31 downto 0));
        level_o : out std_logic_vector(in_lanes - 1 downto 0)
    );
end entity;

architecture test of issue1624_sub is
    signal level_main : std_logic_vector(in_lanes - 1 downto 0);
begin
    level_main_gen: for l in 0 to in_lanes - 1 generate
        level_main(l) <= data_in.data(l)(31);
    end generate;
    level_o <= level_main;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

use work.issue1624_pkg.all;

entity issue1624 is
    port ( d0, d1, d2 : in signed(31 downto 0) := (others => '0');
           level : out std_logic_vector(2 downto 0);
           check_1, check_2 : out boolean );
end entity;

architecture test of issue1624 is
    signal s : interlaced_signal(data(0 to 2)(31 downto 0));
    signal lv : std_logic_vector(2 downto 0);
begin
    s.data <= (d0, d1, d2);
    s.valid <= '1';
    u : entity work.issue1624_sub
        generic map (in_lanes => 3)
        port map (clk => '0', data_in => s, level_o => lv);
    level <= lv;
    check_1 <= lv(0) = d0(31) and lv(1) = d1(31) and lv(2) = d2(31);
    check_2 <= (lv(0) = '1') = (d0 < 0) and (lv(2) = '1') = (d2 < 0);
end architecture;
