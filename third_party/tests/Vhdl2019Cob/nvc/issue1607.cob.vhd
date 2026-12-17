-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/issue1607.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-006): CONDITIONAL EXPRESSIONS as the actuals of a
-- generic map -- `A => 2 when B = 7 else 1` and `B => V(C + 1) when B = 2
-- else '1'` -- and as a constant's initial value, under three values of
-- the outer generic.  Upstream gives the second actual by position after a
-- named one, which LRM 6.5.7.1 forbids; it is named here.  The inner
-- entity, empty upstream, adds its generics to an `in` port here; each
-- check_<n> port is TRUE for every input.
entity X is
  generic ( A : integer; B : bit );
  port ( d : in integer; q : out integer; b_o : out bit );
end entity;
architecture rtl of X is
begin
  q <= d + A;
  b_o <= B;
end architecture;

entity Y is
  generic ( B : integer );
  port ( d : in integer; q : out integer; b_o : out bit );
end entity;
architecture rtl of Y is
  constant C : integer := 2 when B = 7 else 1;
  constant V : bit_vector(1 to 4) := X"1";
begin
  I: entity work.x generic map ( A => 2 when B = 7 else 1,
                                 B => V(C + 1) when B = 2 else '1' )
                   port map ( d => d, q => q, b_o => b_o );
end architecture;

entity issue1607 is
  port ( d : in integer range -1000 to 1000 := 0;
         check_1, check_2, check_3 : out boolean );
end entity;
architecture rtl of issue1607 is
  signal q7, q2, q0 : integer;
  signal b7, b2, b0 : bit;
begin
  u7: entity work.y generic map ( B => 7 ) port map ( d, q7, b7 );
  u2: entity work.y generic map ( B => 2 ) port map ( d, q2, b2 );
  u0: entity work.y generic map ( B => 0 ) port map ( d, q0, b0 );
  -- B = 7: A = 2, C = 2, V(3) = '0' but B /= 2 -> '1'
  check_1 <= q7 = d + 2 and b7 = '1';
  -- B = 2: A = 1, C = 1, V(2) = '0'
  check_2 <= q2 = d + 1 and b2 = '0';
  -- B = 0: A = 1, '1'
  check_3 <= q0 = d + 1 and b0 = '1';
end architecture;
