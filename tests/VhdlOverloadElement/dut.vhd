-- #4774: an enumeration literal two types declare keeps the type its
-- context requires after elaboration (small'pos(f) is 0, not big's 5).
-- #4786: m'element of an unconstrained formal is m's element subtype.
entity dut is
  port (check_1, check_2, check_3, check_4 : out boolean);
end;
architecture a of dut is
  type big is (a, b, c, d, e, f, g);
  type small is (f, g, h, i);
  type mat is array (natural range <>) of bit_vector;
  function first (m : mat) return bit_vector is
    variable res : m'element;
  begin
    res := m(m'left);
    return res;
  end;
  constant m1 : mat(0 to 1)(7 downto 0) := (x"80", x"10");
  constant s : small := g;
begin
  check_1 <= big'pos(f) = 5;
  check_2 <= small'pos(f) = 0;
  check_3 <= small'pos(s) = 1 and small'succ(f) = g;
  check_4 <= first(m1) = x"80";
end;
