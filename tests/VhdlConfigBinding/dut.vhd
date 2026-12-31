-- A configuration specification binds to an entity (LRM 7.3.2.1), and a
-- block configuration within a component configuration needs the component
-- fully bound (LRM 3.4.3).  nvc 1.23.1 and GHDL reject the two marked
-- lines; the rest is legal.
entity leaf is
  port (a : out bit);
end entity;
architecture syn of leaf is
begin
  a <= '1';
end architecture;

entity mid is
  port (b : out bit);
end entity;
architecture syn of mid is
  component leaf is
    port (a : out bit);
  end component;
  for u0 : leaf;                                          -- error
begin
  u0 : leaf port map (a => b);
end architecture;

entity dut is
  port (c, d : out bit);
end entity;
architecture syn of dut is
  component leaf is
    port (a : out bit);
  end component;
begin
  l0 : leaf port map (a => c);
  l1 : leaf port map (a => d);
end architecture;

configuration dut_cfg of dut is
  for syn
    for l0 : leaf
      use entity work.leaf(syn);
      for syn
      end for;
    end for;
    for l1 : leaf
      for syn                                             -- error
      end for;
    end for;
  end for;
end configuration;
