-- A port of a record type with an unconstrained element takes the subtype
-- of its actual (LRM 6.5.6.3) when the actual is an element of an object,
-- not only when it is a whole one (chipsalliance/Surelog#4734):
--   * `s => c(0)`, an element of an array of records, the grammar reading
--     c(0) as a conversion of 0;
--   * `s => c(1)` bound to a mode-view port (a 'converse alias);
--   * `s => r.inner`, a record element of a record.
-- Each port's data element is 8 bits, as its actual's.
-- nvc 1.23.1: l_0 = l_1 = l_2 = 8; check_1 to check_4 TRUE.
package p is
  type rec is record
    ready : bit;
    data : bit_vector;
  end record;
  type rec_arr is array (natural range <>) of rec;
  type outer is record
    tag : bit;
    inner : rec;
  end record;
  view mv of rec is
    ready : in;
    data : out;
  end view;
  alias sv is mv'converse;
end package;

use work.p.all;
entity sub_in is
  port (s : in rec; y : out bit_vector(7 downto 0); l : out integer);
end entity;
architecture a of sub_in is
begin
  y <= s.data;
  l <= s.data'length;
end architecture;

use work.p.all;
entity sub_view is
  port (s : view sv; l : out integer);
end entity;
architecture a of sub_view is
begin
  s.ready <= '1';
  l <= s.data'length;
end architecture;

use work.p.all;
entity dut is
  port (d, e : in bit_vector(7 downto 0);
        y0, y2 : out bit_vector(7 downto 0);
        l_0, l_1, l_2 : out integer;
        check_1, check_2, check_3, check_4 : out boolean);
end entity;
architecture a of dut is
  signal c : rec_arr(1 downto 0)(data(7 downto 0));
  signal r : outer(inner(data(7 downto 0)));
  signal y0i, y2i : bit_vector(7 downto 0);
  signal l0i, l1i, l2i : integer;
begin
  c(0).data <= d;
  c(0).ready <= '0';
  c(1).data <= e;
  r.tag <= '0';
  r.inner <= ('1', e);
  u0: entity work.sub_in port map (s => c(0), y => y0i, l => l0i);
  u1: entity work.sub_view port map (s => c(1), l => l1i);
  u2: entity work.sub_in port map (s => r.inner, y => y2i, l => l2i);
  y0 <= y0i;
  y2 <= y2i;
  l_0 <= l0i;
  l_1 <= l1i;
  l_2 <= l2i;
  check_1 <= y0i = d;
  check_2 <= c(1).ready = '1' and c(1).data = e;
  check_3 <= y2i = e;
  check_4 <= l0i = 8 and l1i = 8 and l2i = 8;
end architecture;
