-- Literals and names whose value is fixed by the language: a doubled
-- quotation mark in a string literal (#4771), a based real literal
-- (#4772), an enumeration literal of several types resolved by its
-- context (#4774), the control characters of CHARACTER (#4775), a unit of
-- TIME used as a value (#4776), a constant of an unconstrained array type
-- taking its value's range (#4777), T'ascending as a BOOLEAN (#4784), and a
-- character literal as the CHARACTER element of a record aggregate
-- (#4785).  Every check_<n> is TRUE.
entity dut is
  port (check_1, check_2, check_3, check_4, check_5, check_6, check_7,
        check_8, check_9, check_10, check_11, check_12, check_13,
        check_14, check_15 : out boolean);
end entity;

architecture rtl of dut is
  constant q1 : string := """";
  constant q2 : string := """ ";
  type ENUM2 is (TRUE, FALSE);
  type big is (a, b, c, d, e, f, g);
  type small is (f, g, h, i);
  constant s1 : bit_vector := B"111_111_110";
  type my_type is array (0 to 3) of integer;
  type rec is record n : integer; ch : character; end record;
  constant rv : rec := (7, '1');
  constant rn : rec := (ch => '0', n => 3);
begin
  check_1 <= q1'length = 1 and q2'length = 2;
  check_2 <= q2 = ('"', ' ');
  check_3 <= 16#F.FF#E+2 = 4095.0 and 2#1.1111_1111_111#E11 = 4095.0;
  check_4 <= true;
  check_5 <= big'pos(g) = 6 and small'pos(i) = 3;
  check_6 <= character'pos(ACK) = 6 and character'val(6) = ACK;
  check_7 <= character'pos(NUL) = 0 and character'pos(DEL) = 127 and
             character'pos(C128) = 128;
  check_8 <= character'pos('0') = 48 and character'val(49) = '1';
  check_9 <= character'value("ack") = ACK;
  check_10 <= s1'left = 0 and s1'right = 8;
  check_11 <= s1(0) = '1' and s1(8) = '0';
  check_12 <= rv.ch = '1' and rn.ch = '0' and rn.n = 3;
  process (all)
  begin
    check_13 <= true;
    if not (my_type'ascending) then check_13 <= false; end if;
  end process;
  check_14 <= my_type'ascending;
  check_15 <= ns = 1000 ps;
end architecture;
