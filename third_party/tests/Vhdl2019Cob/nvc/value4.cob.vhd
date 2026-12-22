-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/value4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: the 'value attribute of an ARRAY of a character-literal
-- enumeration (t_abc_vec'value("abc")).  The upstream case gave an
-- invalid character (an error); here every character is a literal of
-- t_abc.  An `in` port of t_abc_vec is compared with the value, and each
-- check_<n> port is TRUE for every input.
entity value4 is
  port ( s : in bit_vector(1 to 3) := "000";
         eq_o : out boolean;
         check_1, check_2 : out boolean );
end entity;

architecture test of value4 is
  type t_abc is ('a', 'b', 'c');
  type t_abc_vec is array (natural range <>) of t_abc;
  constant c : t_abc_vec := t_abc_vec'value("abc");
  constant d : t_abc_vec := t_abc_vec'value("cab");
  signal v : t_abc_vec(1 to 3);
  function pick (b : bit; x, y : t_abc) return t_abc is
  begin
    if b = '1' then return y; else return x; end if;
  end function;
begin
  v <= (pick(s(1), 'a', 'c'), pick(s(2), 'b', 'a'), pick(s(3), 'c', 'b'));
  eq_o <= v = c;
  check_1 <= c = "abc" and d = "cab" and c'length = 3 and c(c'left) = 'a';
  check_2 <= (v = c) = (s = "000") and (v = d) = (s = "111");
end architecture;
