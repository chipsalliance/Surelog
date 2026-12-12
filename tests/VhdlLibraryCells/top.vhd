library mylib;
entity top is
  port (a : in bit; y1, y2, y3 : out bit);
end entity;
architecture rtl of top is
begin
  i_u : entity work.u port map (a => a, y => y1);
  i_v : entity work.v port map (a => a, y => y2);
  i_m : entity mylib.m port map (a => a, y => y3);
end architecture;
