-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue932.vhd (nvc, GPL-3.0-or-later).
-- An array of UNCONSTRAINED vectors (t_slv_array of std_logic_vector),
-- passed as a SLICE to functions that renumber it from 0 through a
-- constant, a variable and an alias of a constrained subtype, and a signal
-- initialised from a constant of the fully constrained type.  The array is
-- an `in` port, and each upstream assertion is a check_<n> port, TRUE for
-- every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- element constraint of a t_slv_array object is not inferred from its
-- initial value (#4624).
library ieee;
use ieee.std_logic_1164.all;

entity issue932 is
    port ( arr : in std_logic_vector(31 downto 0) := (others => '0');
           y1, y2, y3 : out std_logic_vector(7 downto 0);
           check_1, check_2, check_3, check_4 : out boolean );
end entity issue932;

architecture test of issue932 is

    type t_slv_array is array(natural range <>) of std_logic_vector;

    function get_first_element (
        slv_array : t_slv_array
    ) return std_logic_vector is
        constant slv_array_normalized : t_slv_array(0 to slv_array'length-1) := slv_array;
    begin
        return slv_array_normalized(0);
    end function get_first_element;

    function get_first_element_var (
        slv_array : t_slv_array
    ) return std_logic_vector is
        variable slv_array_normalized : t_slv_array(0 to slv_array'length-1) := slv_array;
    begin
        return slv_array_normalized(0);
    end function get_first_element_var;

    function get_first_element_alias (
        slv_array : t_slv_array
    ) return std_logic_vector is
        alias slv_array_normalized : t_slv_array(0 to slv_array'length-1) is slv_array;
    begin
        return slv_array_normalized(0);
    end function get_first_element_alias;

    constant c_slv_array : t_slv_array(0 to 3)(7 downto 0) := (others=>(others=>'0'));
    signal slv_array_normalized_sig : t_slv_array(0 to c_slv_array'length-1) := c_slv_array;
    signal v_slv_array : t_slv_array(0 to 3)(7 downto 0);
    signal r1, r2, r3 : std_logic_vector(7 downto 0);
begin

    v_slv_array <= (arr(7 downto 0), arr(15 downto 8), arr(23 downto 16), arr(31 downto 24));

    r1 <= get_first_element(v_slv_array(1 to 3));
    r2 <= get_first_element_var(v_slv_array(1 to 3));
    r3 <= get_first_element_alias(v_slv_array(1 to 3));
    y1 <= r1;
    y2 <= r2;
    y3 <= r3;

    check_1 <= r1 = arr(15 downto 8);
    check_2 <= r2 = arr(15 downto 8);
    check_3 <= r3 = arr(15 downto 8);
    check_4 <= slv_array_normalized_sig(0) = X"00";

end architecture test;
