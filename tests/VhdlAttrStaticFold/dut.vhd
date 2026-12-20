-- VHDL-2019 attributes and calls that are static and fold under -synth
-- (chipsalliance/Surelog#4735, #4736, #4737, #4738):
--   * 'length, 'low, 'high of an enumeration subtype (its own range, not
--     its base type's), character'length, boolean'length;
--   * X'range'value (LCS-2016-099) of a port, of a type and its fields
--     left / right / direction, folded; in a function of an unconstrained
--     formal, X'left / X'right / X'ascending;
--   * the predefined to_string of a constant composite: an array of
--     bit_vectors, an integer array, a boolean_vector;
--   * 'path_name / 'instance_name of a package and of a package constant
--     (`:work:attr_fold_pkg:c`), whatever unit names it.
-- nvc 1.23.1 --std=2019: every check_<n> is TRUE; l_warm = 3, l_cool = 3,
-- l_char = 256, l_bool = 2, h_warm = 2 (blue'pos), rv_l = 7, rv_r = 0.
package attr_fold_pkg is
  constant C : integer := 42;
end package;

use work.attr_fold_pkg.all;
entity attr_fold is
  port ( x : in bit_vector(7 downto 0);
         i : in natural range 1 to 19;
         ch : out character;
         l_warm, l_cool, l_char, l_bool, h_warm, rv_l, rv_r : out natural;
         y : out bit;
         check_1, check_2, check_3, check_4, check_5, check_6, check_7,
         check_8 : out boolean );
end entity;

architecture a of attr_fold is
  type color is (red, green, blue, cyan, black);
  subtype warm is color range red to blue;
  subtype cool is color range blue to black;

  type bit_matrix is array (1 to 3) of bit_vector(1 to 5);
  type int_arr is array (0 to 2) of integer;
  constant msg : bit_matrix := (1 to 2 => (others => '1'),
                                others => (others => '0'));
  constant s : string := to_string(msg);
  constant t : string := to_string(int_arr'(1, -2, 30));
  constant u : string := to_string(boolean_vector'(true, false));

  constant L : natural := x'range'value.left;
  constant PC : string := C'path_name;
  constant PP : string := work.attr_fold_pkg'path_name;
  constant PI : string := C'instance_name;

  function low_end (v : bit_vector) return bit is
  begin
    if v'range'value.direction = ascending then
      return v(v'range'value.left);
    else
      return v(v'range'value.right);
    end if;
  end function;

  function count_ones (v : bit_vector) return natural is
    variable n : natural := 0;
  begin
    for k in v'range'value.right to v'range'value.left loop
      if v(k) = '1' then
        n := n + 1;
      end if;
    end loop;
    return n;
  end function;
begin
  l_warm <= warm'length;
  l_cool <= cool'length;
  l_char <= character'length;
  l_bool <= boolean'length;
  h_warm <= warm'pos(warm'high);
  rv_l <= x'range'value.left;
  rv_r <= x'range'value.right;
  y <= low_end(x);
  ch <= s(i);
  check_1 <= warm'length = 3 and cool'length = 3 and color'length = 5
             and character'length = 256 and boolean'length = 2;
  check_2 <= x'range'value = (7, 0, descending) and L = 7
             and x'range'value.direction = descending
             and natural'range'value.direction = ascending;
  check_3 <= low_end(x) = x(0)
             and count_ones(x(3 downto 0)) = bit'pos(x(3)) + bit'pos(x(2))
                                             + bit'pos(x(1)) + bit'pos(x(0));
  check_4 <= s'length = 19 and s = "(11111,11111,00000)";
  check_5 <= t = "(1,-2,30)" and u = "(true,false)";
  check_6 <= PC = ":work:attr_fold_pkg:c" and PP = ":work:attr_fold_pkg:";
  check_7 <= PI = ":work:attr_fold_pkg:c";
  check_8 <= C'path_name = ":work:attr_fold_pkg:c";
end architecture;
