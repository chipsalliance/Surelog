-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/lower/cond2.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-006): a CONDITIONAL RETURN inside a FOR LOOP --
-- `return i when strings(i) = s;` searches a table and falls through to
-- `return natural'right` (here 15) -- and a procedure whose loop leaves
-- by `return` from both arms of an if.  The upstream searched an access
-- to an array of strings inside a protected type; here the table is a
-- constant array of bit_vectors in a package body, the key comes from
-- an `in` port, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_2 and check_3 are not proven on read_uhdm's
-- netlist: a loop over x'range of an unconstrained formal that returns, and
-- the attributes of a slice actual, are not evaluated (uhdm2rtlil #2196).
package cond2_pkg is
    type nib_array is array (natural range <>) of bit_vector(3 downto 0);
    function get_idx (s : bit_vector(3 downto 0)) return natural;
    procedure first_bit (x : bit_vector; variable idx : out integer;
                         variable one : out boolean);
end package;

package body cond2_pkg is
    constant strings : nib_array(0 to 4) := ("0011", "0101", "1001", "1111", "0101");

    function get_idx (s : bit_vector(3 downto 0)) return natural is
    begin
        for i in strings'range loop
            return i when strings(i) = s;
        end loop;
        return 15;
    end function;

    procedure first_bit (x : bit_vector; variable idx : out integer;
                         variable one : out boolean) is
    begin
        idx := -1;
        one := false;
        for i in x'range loop
            idx := i;
            if x(i) = '1' then
                one := true;
                return;
            else
                return;
            end if;
        end loop;
    end procedure;
end package body;

use work.cond2_pkg.all;

entity cond2 is
    port ( k : in bit_vector(3 downto 0) := "0000";
           idx_o : out natural;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of cond2 is
begin
    process (k) is
        variable idx : natural;
        variable fb : integer;
        variable one : boolean;
        variable expect : natural;
    begin
        idx := get_idx(k);
        idx_o <= idx;
        case k is
            when "0011" => expect := 0;
            when "0101" => expect := 1;   -- the first of the two "0101"
            when "1001" => expect := 2;
            when "1111" => expect := 3;
            when others => expect := 15;
        end case;
        check_1 <= idx = expect;
        first_bit(k, fb, one);
        check_2 <= fb = 3 and one = (k(3) = '1');
        first_bit(k(3 downto 4), fb, one);  -- a null slice: no iteration
        check_3 <= fb = -1 and not one;
    end process;
end architecture;
