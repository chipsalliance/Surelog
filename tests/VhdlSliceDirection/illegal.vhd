-- Slices written against the direction of their prefix (LRM 8.5;
-- chipsalliance/Surelog#4732): each is an error, the null x(2 downto 5)
-- included, which is not the null x(2 to 5).  nvc 1.23.1 rejects lines
-- 30 to 34 at analysis ("range direction of slice DOWNTO does not match
-- prefix TO", and TO / DOWNTO), and y6 (x(st), st a descending subtype)
-- and y7 (a slice of a function's unconstrained result) when it runs.
-- Surelog reports the first six (EL0566); y7, whose prefix's direction
-- is known only per call, is not reported.
entity slice_illegal is
  port (x : in bit_vector(0 to 7); z : in bit_vector(7 downto 0);
        y1, y2, y3, y4, y5, y6, y7 : out bit_vector(3 downto 0));
end entity;
architecture rtl of slice_illegal is
  type rec is record
    f : bit_vector(7 downto 0);
  end record;
  type mat is array (0 to 1) of bit_vector(7 downto 0);
  subtype st is integer range 5 downto 2;
  function g(v : bit_vector(7 downto 0)) return bit_vector is
    variable t : bit_vector(7 downto 0);
  begin
    t := v;
    return t;
  end function;
  signal r : rec;
  signal m : mat;
begin
  r.f <= z;
  m(0) <= z;
  y1 <= x(2 downto 5) & x(0 to 3);
  y2 <= x(5 downto 2);
  y3 <= z(2 to 5);
  y4 <= r.f(1 to 4);
  y5 <= m(0)(0 to 3);
  y6 <= x(st);
  y7 <= g(z)(0 to 3);
end architecture;
