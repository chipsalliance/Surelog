-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/value3.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: the 'value attribute of a COMPOSITE type, an array of
-- records (t_pair_pair'value("((1,2), (3,  4))")), with spaces between
-- the elements.  The upstream case gave a value of the wrong length (an
-- error); here the length is right.  An `in` port selects the element
-- read, and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- constant c compared with an aggregate is false (uhdm2rtlil #2275, a
-- reader regression).
entity value3 is
  port ( sel : in bit := '0';
         x_o, y_o : out integer;
         check_1, check_2 : out boolean );
end entity;

architecture test of value3 is
  type t_pair is record
    x, y : integer;
  end record;
  type t_pair_pair is array (1 to 2) of t_pair;
  constant c : t_pair_pair := t_pair_pair'value("((1,2), (3,  4))");
  signal i : integer range 1 to 2;
begin
  i <= 2 when sel = '1' else 1;
  x_o <= c(i).x;
  y_o <= c(i).y;
  check_1 <= c = ((1, 2), (3, 4));
  check_2 <= c(i).x = 2 * i - 1 and c(i).y = 2 * i;
end architecture;
