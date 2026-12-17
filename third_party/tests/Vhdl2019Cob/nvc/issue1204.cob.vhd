-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/elab/issue1204.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a MODE-VIEW port passed straight through from a top-level
-- entity to a sub-entity's view port, and the OPTIONAL TRAILING SEMICOLON
-- of an interface list (LCS-2016-071a: `module_port : view if_view;` before
-- the closing parenthesis, in a port list and a generic list).  The
-- sub-entity, empty upstream, drives y with x rotated by its generic; the top's view port carries
-- the data, and each check_<n> port is TRUE for every input.
package interface is
    type t_rec is record
        x, y : bit_vector(7 downto 0);
    end record;

    view if_view of t_rec is
        x : in;
        y : out;
    end view;
end package;

-------------------------------------------------------------------------------

use work.interface.all;

entity module is
    generic (
        k : integer := 3;
        );
    port (
        module_port : view if_view;
        );
end entity module;

architecture test of module is
begin
    module_port.y <= module_port.x rol k;
end architecture;

-----------------------------------------------------------------------------

use work.interface.all;

entity issue1204 is
  port (
    top_port : view if_view;
    a : in bit_vector(7 downto 0) := x"00";
    b_o : out bit_vector(7 downto 0);
    check_1, check_2 : out boolean;
  );
end entity issue1204;

architecture logic of issue1204 is
    signal r : t_rec;
begin
    module_inst : entity work.module
        port map (
            module_port => top_port
            );

    r.x <= a;
    second : entity work.module
        generic map (k => 2)
        port map (module_port => r);
    b_o <= r.y;

    check_1 <= top_port.y = top_port.x rol 3;
    check_2 <= r.y = a rol 2;
end architecture logic;
