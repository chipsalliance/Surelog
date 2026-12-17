-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/lcs2016_18.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-018): the 'INDEX and 'ELEMENT attributes -- the
-- index subtype of a dimension of an array type or object (T'index is the
-- first dimension, T'index(2) the second; an object's is its own index
-- range) and the element subtype of an array object -- used as the subtypes of variables, constants and a
-- subtype declaration.  ('designated_subtype of an access type is not
-- synthesizable and is dropped.)  Values come from `in` ports, and each
-- check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_2 is not proven: v2'index(1) folds to the type's
-- index subtype -1000 to 1000 (Surelog #4675), and small_map'index'low is
-- not folded (Surelog #4676).
entity lcs2016_18 is
  port ( a : in integer range -1000 to 1000 := 0;
         b : in boolean := false;
         d : in bit_vector(3 downto 0) := "0000";
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lcs2016_18 is
    type int_map is array (integer range <>, boolean range <>) of integer;
    subtype small is integer range -1000 to 1000;
    type small_map is array (small range <>, boolean range <>) of bit_vector(3 downto 0);
    constant c7 : int_map'index := 23;
    constant c8 : int_map'index(2) := true;
begin

    p2: process (a, b, d) is
        variable i1 : int_map'index := 0;
        variable i2 : int_map'index(2) := false;
        variable v2 : small_map(1 to 3, false to true);
        subtype s1 is v2'index(1);
        variable i3 : s1 := 1;
        variable e : v2'element;
        constant c13 : v2'index(1) := 2;
    begin
        i1 := a;
        i2 := b;
        i3 := 1 + a mod 3;
        e := d;
        v2(2, b) := e;
        check_1 <= i1 = a and i2 = b and c7 = 23 and c8;
        check_2 <= s1'low = 1 and s1'high = 3 and i3 = 1 + a mod 3 and c13 = 2
                   and small_map'index'low = -1000;
        check_3 <= e'length = 4 and e'left = 3 and e = d;
        check_4 <= v2(2, b) = d;
    end process;

end architecture;
