-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1424.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: the implicit TO_STRING OF A COMPOSITE -- an array of
-- bit_vectors (the upstream bit_matrix, `(11111,11111,00000)`), an
-- integer array and a boolean_vector -- as the value of constants, with
-- 'length of the result and msg'element'length.  The upstream printed the
-- strings; here the characters are read back at an index taken from an
-- `in` port, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist:
-- Surelog does not fold to_string of a composite constant (Surelog
-- #4737).
entity issue1424 is
  port ( i : in natural range 1 to 19 := 1;
         c : out character;
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture arch of issue1424 is
  type bit_matrix is array (1 to 3) of bit_vector(1 to 5);
  type int_arr is array (0 to 2) of integer;

  constant msg : bit_matrix := (1 to 2 => (others => '1'),
                                others => (others => '0'));
  constant s : string := to_string(msg);
  constant t : string := to_string(int_arr'(1, -2, 30));
  constant u : string := to_string(boolean_vector'(true, false));
  constant REF : string(1 to 19) := "(11111,11111,00000)";
begin
  c <= s(i);
  check_1 <= s'length = 19
             and s'length = msg'length * (msg'element'length + 1) + 1;
  check_2 <= s(i) = REF(i);
  check_3 <= t = "(1,-2,30)" and t'length = 9;
  check_4 <= u = "(true,false)";
end architecture;
