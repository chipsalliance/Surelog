-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_72b.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-072b): a function with a RETURN IDENTIFIER --
-- `return result_t of integer_vector` -- whose result subtype is taken from
-- the target of each call, so the function body sizes its local result by
-- result_t (a signal initial value, a constant and variables of three
-- widths).  The base value comes from an `in` port, and each check_<n> port
-- is TRUE for every input.
-- EXPECTED TO FAIL: check_2, check_3 and check_4 are not proven on
-- read_uhdm's netlist: iota's descending result comes back reversed
-- (uhdm2rtlil #2277), the constant c1 compared with an aggregate and s1
-- initialised from iota(5) are wrong (uhdm2rtlil #2275), and x'length of
-- resize's unconstrained formal is not evaluated (uhdm2rtlil #2196).
entity lcs2016_72b is
  port ( a : in integer range -1000 to 1000 := 0;
         y_o : out integer;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lcs2016_72b is

    function iota (base : integer) return result_t of integer_vector is
        variable result : result_t;
        variable counter : integer := base;
    begin
        for i in result'range loop
            result(i) := counter;
            counter := counter + 1;
        end loop;
        return result;
    end function;

    function resize (x : integer_vector) return rv_t of integer_vector is
        alias xa : integer_vector(x'length - 1 downto 0) is x;
        variable rv : rv_t := (others => 0);
        constant bound : integer := minimum(x'length, rv'length) - 1;
    begin
        if bound >= 0 then
            rv(bound downto 0) := xa(bound downto 0);
        end if;
        return rv;
    end function;

    signal s1 : integer_vector(1 to 2) := iota(5);

begin

    process (a, s1) is
        variable v1 : integer_vector(1 to 3);
        variable v4 : integer_vector(3 downto 0);
        variable v5 : integer_vector(4 downto 0);
        constant c1 : integer_vector(1 to 2) := iota(7);
    begin
        v1 := iota(a);
        v4 := iota(a);
        v5 := resize((a, a + 1));
        y_o <= v1(3);
        check_1 <= v1 = (a, a + 1, a + 2);
        check_2 <= v4(3) = a and v4(0) = a + 3;
        check_3 <= s1 = (5, 6) and c1 = (7, 8);
        check_4 <= v5 = (0, 0, 0, a, a + 1);
    end process;

end architecture;
