-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/alias2.vhd (nvc, GPL-3.0-or-later; named alias2s here,
-- NvcRegress's alias2 being another case).
-- VHDL-2019: ALIASES OF SUBPROGRAMS with signatures -- of a function whose
-- result is NAMED (`return rv of bit_vector`, LCS-2016-072b), of a
-- procedure (`alias fb1 is foobar [bit_vector, bit_vector]`), an alias of
-- that alias, and an alias picking one of two overloads by its signature
-- -- and an ALIAS OF A COMPONENT (`alias acomp is comp`, nvc issue 1276)
-- instantiated by the alias and bound to the entity comp by default.
-- The upstream aliased the methods of a protected type, which is not
-- synthesizable; here the functions are plain subprograms of the
-- architecture, the data comes from `in` ports, and each check_<n> port is
-- TRUE for every input.
entity comp is
  port ( a : in bit_vector(3 downto 0); y : out bit_vector(3 downto 0) );
end entity;

architecture rtl of comp is
begin
  y <= a rol 1;
end architecture;

entity alias2s is
  port ( x : in bit_vector(3 downto 0) := x"0";
         n : in natural range 0 to 15 := 0;
         y : out bit_vector(3 downto 0);
         check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of alias2s is
  function get_bits (x : bit_vector) return rv of bit_vector is
  begin
    return (rv'range => '1') xor x;
  end function;

  function twice (k : natural) return natural is
  begin
    return 2 * k;
  end function;

  function twice (b : bit_vector) return bit_vector is
  begin
    return b(b'left - 1 downto b'right) & '0';
  end function;

  procedure foobar (signal s : out bit_vector; v : bit_vector) is
  begin
    s <= v xor "0101";
  end procedure;

  alias bits is get_bits [bit_vector return bit_vector];
  alias tw_n is twice [natural return natural];
  alias tw_b is twice [bit_vector return bit_vector];
  alias fb1 is foobar [bit_vector, bit_vector];
  alias fb2 is fb1 [bit_vector, bit_vector];

  component comp is
    port ( a : in bit_vector(3 downto 0); y : out bit_vector(3 downto 0) );
  end component;

  alias acomp is comp;

  signal p, q, b : bit_vector(3 downto 0);
begin
  fb2(p, x);

  u1: acomp port map (a => x, y => q);

  b <= bits(x);
  y <= b;
  check_1 <= b = not x;
  check_2 <= tw_n(n) = n + n;
  check_3 <= tw_b(x) = (x sll 1);
  check_4 <= p = (x xor "0101");
  check_5 <= q = (x rol 1);
end architecture;
