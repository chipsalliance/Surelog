-- An element of a constant array, and a bit of a constant vector, read
-- through the array's DECLARED index range (chipsalliance/Surelog#4709):
-- `g(1)` of `g : t_abc_vec(1 to 3) := (xa, xb, xc)` is xa, the element at
-- `index - left` (ascending) or `left - index` (descending) from the left of
-- the value, not the one at the raw index.
--   * arrays of an enumeration, of integers and of std_logic_vector, with
--     ascending and descending ranges not starting at 0, and a negative one;
--   * std_logic_vector constants `(4 to 7)` and `(7 downto 4)`;
--   * an element read inside an arithmetic expression;
--   * negative, ascending and descending ranges of arrays of bit_vector,
--     a row of one and a bit of that row, a vector of bits indexed from -2,
--     and a two-dimensional array (#4725).
-- Every c<n> is true and i1 is 60 (nvc 1.23.1); under -elabuhdm each one
-- folds to that constant, but the slices c19 and c20, left unfolded.  An
-- element of a row is read through the row's declared range (#4821).
library ieee;
use ieee.std_logic_1164.all;
entity enumfold is
  port (c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
        c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37 : out boolean;
        i1 : out integer);
end;
architecture rtl of enumfold is
  type t_abc is (xa, xb, xc);
  type t_abc_vec is array (natural range <>) of t_abc;
  type t_int_vec is array (natural range <>) of integer;
  type t_iv is array (integer range <>) of integer;
  type t_slv_vec is array (natural range <>) of std_logic_vector(1 downto 0);
  constant g : t_abc_vec(1 to 3) := (xa, xb, xc);
  constant gd : t_abc_vec(5 downto 3) := (xa, xb, xc);
  constant n : t_int_vec(2 to 4) := (10, 20, 30);
  constant nd : t_int_vec(7 downto 6) := (40, 50);
  constant u : std_logic_vector(4 to 7) := "1000";
  constant ud : std_logic_vector(7 downto 4) := "1000";
  constant m : t_iv(-1 to 1) := (7, 8, 9);
  constant w : t_slv_vec(3 downto 2) := ("01", "10");
  type t_bv4_vec is array (integer range <>) of bit_vector(0 to 3);
  constant p : t_bv4_vec(1 downto -1) := (x"c", x"3", x"a");
  constant q : t_bv4_vec(-1 to 1) := (x"5", x"a", x"7");
  type t_bits is array (integer range <>) of bit;
  constant v : t_bits(-2 to 1) := "1100";
  constant vd : t_bits(1 downto -2) := "1100";
  constant row : bit_vector(0 to 3) := p(1);
  type t_bit2 is array (1 downto -1, 0 to 3) of bit;
  constant md : t_bit2 := ("1100", "0011", "1010");
begin
  c1 <= g(1) = xa;
  c2 <= g(2) = xb;
  c3 <= g(3) = xc;
  c4 <= gd(5) = xa;
  c5 <= gd(4) = xb;
  c6 <= gd(3) = xc;
  c7 <= n(2) = 10;
  c8 <= n(4) = 30;
  c9 <= nd(7) = 40;
  c10 <= nd(6) = 50;
  c11 <= u(4) = '1';
  c12 <= u(7) = '0';
  c13 <= ud(7) = '1';
  c14 <= ud(4) = '0';
  c15 <= w(3) = "01";
  c16 <= w(2) = "10";
  c17 <= n(3) + 1 = 21;
  c18 <= nd(6) - nd(7) = 10;
  c19 <= u(4 to 5) = "10";
  c20 <= ud(7 downto 6) = "10";
  c21 <= m(-1) = 7;
  c22 <= m(1) = 9;
  c23 <= p(1) = x"c";
  c24 <= p(-1) = x"a";
  c25 <= p(1)(0) = '1';
  c26 <= p(1)(3) = '0';
  c27 <= q(-1) = x"5";
  c28 <= q(1)(1) = '1';
  c29 <= v(-2) = '1';
  c30 <= v(1) = '0';
  c31 <= vd(1) = '1';
  c32 <= vd(-2) = '0';
  c33 <= row(0) = '1';
  c34 <= row(3) = '0';
  c35 <= md(1, 0) = '1';
  c36 <= md(-1, 3) = '0';
  c37 <= md(0, 2) = '1';
  i1 <= n(3) + nd(7);
end;
