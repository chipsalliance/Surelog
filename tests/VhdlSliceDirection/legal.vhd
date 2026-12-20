-- A slice runs in the direction of its prefix's index range: one written
-- against it is an error, null or not (LRM 8.5; chipsalliance/Surelog#4732).
-- Every slice of this file runs with its prefix, null ones included, and
-- reports nothing; illegal.vhd has the opposite-direction ones.
--   * x(5 to 2) of an ascending x and z(2 downto 5) of a descending z are
--     null: 'length 0, and a & null = a;
--   * a slice of a record element, of an array element, by a subtype
--     name, and of a function result.
-- nvc 1.23.1: y = w = a, l = m = 0; check_1 to check_3 TRUE.
entity slice_legal is
  port (a : in bit_vector(3 downto 0); x : in bit_vector(0 to 7);
        z : in bit_vector(7 downto 0);
        y, w, v1, v2, v3, v4 : out bit_vector(3 downto 0);
        l, m : out integer range 0 to 31;
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of slice_legal is
  type rec is record
    f : bit_vector(7 downto 0);
  end record;
  type mat is array (0 to 1) of bit_vector(7 downto 0);
  subtype st is integer range 2 to 5;
  function g(v : bit_vector(7 downto 0)) return bit_vector is
    variable t : bit_vector(7 downto 0);
  begin
    t := v;
    return t;
  end function;
  signal r : rec;
  signal mm : mat;
begin
  r.f <= z;
  mm(0) <= z;
  y <= x(5 to 2) & a;      -- null slice: y = a
  l <= x(5 to 2)'length;   -- 0
  w <= z(2 downto 5) & a;  -- null slice: w = a
  m <= z(2 downto 5)'length;
  v1 <= r.f(4 downto 1);
  v2 <= mm(0)(3 downto 0);
  v3 <= x(st);
  v4 <= g(z)(7 downto 4);
  check_1 <= y = a and l = 0;
  check_2 <= w = a and m = 0;
  check_3 <= v1 = z(4 downto 1) and v2 = z(3 downto 0) and
             v3 = x(2 to 5) and v4 = z(7 downto 4);
end architecture;
