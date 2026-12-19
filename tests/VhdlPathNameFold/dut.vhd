-- E'simple_name, E'path_name and E'instance_name are static: under -synth
-- each is folded to the string constant it denotes, in the top and in the
-- instances below it, generate labels included.
entity leaf is
  generic (N : integer := 0);
  port (p, q, r : out boolean);
end entity;

architecture rtl of leaf is
  signal s : bit;
begin
  p <= leaf'path_name = ":top:u1:" when N = 0 else
       leaf'path_name = ":top:g(1):u2:";
  q <= s'path_name = ":top:u1:s" when N = 0 else
       s'instance_name = ":top(rtl):g(1):u2@leaf(rtl):s";
  r <= s'simple_name = "s";
end architecture;

entity top is
  port (check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture rtl of top is
  signal a, b, c, d, e, f : boolean;
begin
  u1 : entity work.leaf port map (a, b, c);
  g : for i in 1 to 1 generate
    u2 : entity work.leaf generic map (N => i) port map (d, e, f);
  end generate;
  check_1 <= top'path_name = ":top:" and top'instance_name = ":top(rtl):";
  check_2 <= a and b and c;
  check_3 <= d and e and f;
  check_4 <= a'simple_name = "a";
end architecture;
