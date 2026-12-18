-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/elab/assert8.vhd (nvc, GPL-3.0-or-later).
-- A CONSTANT INITIALISED BY A FUNCTION that ASSERTS on the entity's
-- generic (`constant g_ok : boolean := check_g;`, the function reading
-- the generic g, its message built with integer'image) beside a
-- component instance, analyzed as VHDL-2019 as upstream.  The entity is
-- instantiated with its default and with g mapped; the upstream entity
-- only buffered i, here g also selects how many times i is inverted and
-- the function's result is an output.  The data comes from `in` ports,
-- and each check_<n> port is TRUE for every input.
entity assert8_buf is
  port (i : in bit; o : out bit);
end entity;

architecture a of assert8_buf is
begin
  o <= i;
end architecture;

entity assert8_ent is
  generic (g : integer := 1);
  port (i : in bit; o : out bit; ok : out boolean; gg : out integer);
end entity;

architecture a of assert8_ent is
  component assert8_buf is
    port (i : in bit; o : out bit);
  end component;

  function check_g return boolean is
  begin
    assert g < 10 report "G = " & integer'image(g) & " is too large"
      severity failure;
    return g < 10;
  end function;

  function twice return integer is
  begin
    return 2 * g;
  end function;

  constant g_ok : boolean := check_g;
  constant g2 : integer := twice;
  signal t : bit;
begin
  buf_i : assert8_buf port map (i => i, o => t);
  o <= t when g mod 2 = 0 else not t;
  ok <= g_ok;
  gg <= g2;
end architecture;

entity assert8 is
  port (i : in bit := '0';
        o1, o2 : out bit;
        check_1, check_2, check_3 : out boolean);
end entity;

architecture a of assert8 is
  signal ok1, ok2 : boolean;
  signal g1, g2 : integer;
  signal o1_i, o2_i : bit;
begin
  u1 : entity work.assert8_ent port map (i, o1_i, ok1, g1);
  u2 : entity work.assert8_ent generic map (g => 4) port map (i, o2_i, ok2, g2);
  o1 <= o1_i;
  o2 <= o2_i;
  check_1 <= ok1 and ok2;
  check_2 <= g1 = 2 and g2 = 8;
  check_3 <= o1_i = not i and o2_i = i;
end architecture;
