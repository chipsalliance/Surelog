-- A port map actual is evaluated in the scope of the instance that holds
-- the port map, with the instantiating entity's generics, constants and
-- generate parameters, not the generics of the instance it connects
-- (chipsalliance/Surelog, GhdlSynth issue2273). pmv has W = 8 and gives its
-- instances W => W - 4 = 4: an index or bound folded with the instance's
-- W = 4 lands on the wrong bits.
-- nvc 1.23.1: y = "10", y2 = "10", y3 = "10", z = "11110000", q = "1100",
-- y6 = "10", y7 = '1'.
entity pm_sub is
  generic (W : integer := 1);
  port (o : out bit);
end entity;
architecture a of pm_sub is
begin
  o <= '1' when W = 4 else '0';
end architecture;

entity pm_vec is
  generic (N : integer := 1);
  port (o : out bit_vector(N - 1 downto 0));
end entity;
architecture a of pm_vec is
begin
  o <= (others => '1');
end architecture;

entity pm_in is
  generic (W : integer := 1);
  port (a : in integer; o : out bit);
end entity;
architecture a of pm_in is
begin
  o <= '1' when a = 7 else '0';
end architecture;

entity pmv is
  generic (W : integer := 8);
  port (y, y2, y3, y6 : out bit_vector(1 downto 0);
        z : out bit_vector(7 downto 0);
        q : out bit_vector(3 downto 0);
        y7 : out bit);
end entity;
architecture a of pmv is
  component pm_sub is
    generic (W : integer := 1);
    port (o : out bit);
  end component;
  constant C : integer := W / 4 - 1;
begin
  -- Named association: the index (W - 1) / 4 is 1, not (4 - 1) / 4 = 0.
  y(0) <= '0';
  u1 : entity work.pm_sub generic map (W => W - 4) port map (o => y((W - 1) / 4));
  -- Positional association.
  y2(0) <= '0';
  u2 : entity work.pm_sub generic map (W - 4) port map (y2((W - 1) / 4));
  -- A component instantiation.
  y3(0) <= '0';
  u3 : pm_sub generic map (W => W - 4) port map (o => y3((W - 1) / 4));
  -- Slice bounds: z(7 downto 4), not z(3 downto 0).
  z(W - 5 downto 0) <= (others => '0');
  u4 : entity work.pm_vec generic map (N => W - 4) port map (o => z(W - 1 downto W - 4));
  -- In a generate: the generate parameter and the generic: q(2), q(3).
  q(1 downto 0) <= "00";
  g : for i in 0 to 1 generate
    u5 : entity work.pm_sub generic map (W => W - 4) port map (o => q(i + 2 * ((W - 1) / 4)));
  end generate;
  -- A constant of the instantiating architecture.
  y6(0) <= '0';
  u6 : entity work.pm_sub generic map (W => W - 4) port map (o => y6(C));
  -- An expression actual of an input: W - 1 = 7, not 3.
  u7 : entity work.pm_in generic map (W => W - 4) port map (a => W - 1, o => y7);
end architecture;
