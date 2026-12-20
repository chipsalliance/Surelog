-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.4.2.3, 6.4.2.4, LCS-2016-019).
-- VHDL-2019: SIGNALS and VARIABLES of unconstrained array types whose
-- constraint is INFERRED FROM THE INITIAL VALUE -- `signal s : bit_vector
-- := C` (a concatenation, 0 to 9), `variable v : unsigned := resize(...)`
-- (11 downto 0), `variable iv : integer_vector := (...)` -- then written
-- from the ports and read through their inferred ranges ('length, 'left,
-- 'high, a loop over 'range).  The data comes from `in` ports; each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_3 and check_4 are not proven on read_uhdm's
-- netlist: Surelog gives the variable v of numeric_bit's unsigned no
-- constraint from its initial value resize(...) (Surelog #4755).
library ieee;
use ieee.numeric_bit.all;

entity lrm_inferred_constraints is
    port ( d : in bit_vector(7 downto 0) := x"5C";
           k : in natural range 0 to 15 := 9;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_inferred_constraints is
    constant C : bit_vector := x"A5" & "01";
    signal s : bit_vector := C;
    signal sum_o : natural;
    signal w_o : unsigned(11 downto 0);
    signal len_ok : boolean;
begin
    s <= d & "11";

    process (d, k) is
        variable v : unsigned := resize(unsigned'(x"3"), 12);
        variable iv : integer_vector := (10, 20, 30);
        variable acc : natural;
    begin
        v := unsigned(d) & "0000";
        v := v + k;
        iv(iv'left) := k;
        iv(iv'high) := 2 * k;
        acc := 0;
        for i in iv'range loop
            acc := acc + iv(i);
        end loop;
        sum_o <= acc;
        w_o <= v;
        len_ok <= v'length = 12 and v'left = 11 and iv'length = 3
                  and iv'left = 0 and iv'high = 2;
    end process;

    check_1 <= s'length = 10 and s'left = 0 and s'right = 9;
    check_2 <= s(0 to 7) = d and s(8 to 9) = "11";
    check_3 <= w_o = unsigned(d) * 16 + k;
    check_4 <= len_ok and sum_o = 3 * k + 20;
end architecture;
