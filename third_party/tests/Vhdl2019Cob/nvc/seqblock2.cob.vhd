-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/seqblock2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a SEQUENTIAL BLOCK statement inside a for loop, declaring a
-- constant from the loop parameter on each iteration and using it to
-- index the target.  The upstream drove a resolved std_logic_vector from
-- two processes (one of them through the block) and observed "X11"; here
-- one process writes every element through the block, from an `in` port,
-- and check_<n> ports are TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- block's constant c := i is not folded per loop iteration, so x is
-- never written (a read_uhdm defect, not Surelog's).
library ieee;
use ieee.std_logic_1164.all;

entity seqblock2 is
    port ( d : in std_logic_vector(1 to 3) := "000";
           x_o : out std_logic_vector(1 to 3);
           check_1, check_2 : out boolean );
end entity;

architecture test of seqblock2 is
    signal x : std_logic_vector(1 to 3);
begin

    process (d) is
    begin
        for i in 1 to 3 loop
            block is
                constant c : natural := i;
                constant m : natural := 4 - i;
            begin
                x(c) <= d(m);
            end block;
        end loop;
    end process;

    x_o <= x;
    check_1 <= x = (d(3), d(2), d(1));
    check_2 <= x(2) = d(2);

end architecture;
