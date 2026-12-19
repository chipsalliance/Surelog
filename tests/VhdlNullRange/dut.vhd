-- A null range is null in the direction it is written in, whatever its
-- bounds (chipsalliance/Surelog#4730): `40 to 25` is ascending and has no
-- element, `2 downto 5` is descending and has none (LRM 5.2.1).  Its
-- attributes fold from that direction, and a loop or a generate over its
-- 'range runs no time.
--   * a signal, a constant and a port of null ranges, ascending and
--     descending, against a non-null control;
--   * 'length, 'ascending, 'low, 'high (of a null range, low > high);
--   * for loops and a generate over x'range of null ranges, ascending
--     and descending;
--   * an unconstrained port whose actual is a null signal.
-- nvc 1.23.1: l_n = l_cn = l_d = l_p = l_u = 0, l_ok = 4; a_n = a_cn =
-- a_ok = true, a_d = false; lo_n = 40, hi_n = 25, lo_d = 5, hi_d = 2;
-- c_n = c_d = c_p = g_n = 0, c_ok = 4.
entity null_sub is
  port (p : in bit_vector; l_u : out integer);
end entity;
architecture rtl of null_sub is
begin
  l_u <= p'length;
end architecture;

entity null_range is
  port (p : in bit_vector(7 to 0);
        l_n, l_cn, l_d, l_ok, l_p, l_u : out integer;
        a_n, a_cn, a_d, a_ok : out boolean;
        lo_n, hi_n, lo_d, hi_d : out integer;
        c_n, c_d, c_ok, c_p, g_n : out integer);
end entity;
architecture rtl of null_range is
  signal n : bit_vector(40 to 25);
  constant cn : integer_vector(5 to 2) := (others => 0);
  signal d : bit_vector(2 downto 5);
  signal ok : bit_vector(3 to 6);
  signal gen : bit_vector(0 to 3) := (others => '0');
begin
  l_n <= n'length;
  l_cn <= cn'length;
  l_d <= d'length;
  l_ok <= ok'length;
  l_p <= p'length;
  a_n <= n'ascending;
  a_cn <= cn'ascending;
  a_d <= d'ascending;
  a_ok <= ok'ascending;
  lo_n <= n'low;
  hi_n <= n'high;
  lo_d <= d'low;
  hi_d <= d'high;
  process (all)
    variable c : integer;
  begin
    c := 0;
    for i in n'range loop
      c := c + 1;
    end loop;
    c_n <= c;
  end process;
  process (all)
    variable c : integer;
  begin
    c := 0;
    for i in d'range loop
      c := c + 1;
    end loop;
    c_d <= c;
  end process;
  process (all)
    variable c : integer;
  begin
    c := 0;
    for i in ok'range loop
      c := c + 1;
    end loop;
    c_ok <= c;
  end process;
  process (all)
    variable c : integer;
  begin
    c := 0;
    for i in p'range loop
      c := c + 1;
    end loop;
    c_p <= c;
  end process;
  g : for i in n'range generate
    gen(0) <= '1';
  end generate;
  g_n <= 1 when gen(0) = '1' else 0;
  u : entity work.null_sub port map (p => n, l_u => l_u);
end architecture;
