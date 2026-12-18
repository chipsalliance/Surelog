-- A loop index in an instantiated entity binds to the loop's own variable,
-- never to the generate parameter of the same name of the instantiating
-- architecture (#4692); process and function variables likewise.
entity child is
  generic (K : positive := 2);
  port (o, p : out integer);
end entity;
architecture rtl of child is
  type int_vec is array (natural range <>) of integer;
  function compute return int_vec is
    variable res : int_vec(K-1 downto 0);
    variable v : integer := 3;
  begin
    for i in res'range loop
      res(i) := i + v;
    end loop;
    return res;
  end function;
  constant BLOCKS : int_vec(K-1 downto 0) := compute;
begin
  process (all)
    variable acc : integer;
  begin
    acc := 0;
    for i in 0 to K loop
      acc := acc + i;
    end loop;
    p <= acc;
  end process;
  o <= BLOCKS(0);
end architecture;

entity top is
  port (o0, o1, p0, p1 : out integer);
end entity;
architecture rtl of top is
  type int_arr is array (0 to 1) of integer;
  signal os, ps : int_arr;
  signal v, acc : integer := 100;
begin
  gen : for i in 0 to 1 generate
    u : entity work.child generic map (K => i + 2)
      port map (o => os(i), p => ps(i));
  end generate;
  o0 <= os(0);
  o1 <= os(1);
  p0 <= ps(0);
  p1 <= ps(1);
end architecture;
