-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/view1.vhd (nvc, GPL-3.0-or-later; named view1p here,
-- NvcRegress's view1 being another case).
-- VHDL-2019: a BLOCK whose port is a MODE VIEW of a record with an
-- UNCONSTRAINED element, the element constrained IN THE PORT
-- declaration (`port (s : view st_source_v of st_t(data(7 downto 0)))`),
-- mapped to a signal of the record subtype constrained the same way.
-- (The upstream, a parser test, wrote `view st_source_v(data(7 downto
-- 0))`, which nvc 1.23.1 and GHDL do not analyze.)  The upstream
-- block was empty; here it drives data from an `in` port through a
-- second block port, and each check_<n> port is TRUE for every input.
entity view1p is
  port ( x : in bit_vector(7 downto 0) := x"00";
         y : out bit_vector(7 downto 0);
         check_1, check_2 : out boolean );
end entity;

architecture rtl of view1p is
  type st_t is record
    data : bit_vector;
    valid : bit;
  end record;

  view st_source_v of st_t is
    data : out;
    valid : out;
  end view;

  signal d : st_t(data(7 downto 0));
begin
  b1 : block
    port (s : view st_source_v of st_t(data(7 downto 0)); i : in bit_vector(7 downto 0));
    port map (s => d, i => x);
  begin
    s.data <= i rol 3;
    s.valid <= i(0) xor i(7);
  end block;

  y <= d.data;
  check_1 <= d.data = (x rol 3) and d.data'length = 8;
  check_2 <= d.valid = (x(0) xor x(7));
end architecture;
