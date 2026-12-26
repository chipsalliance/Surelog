-- A block's port map is written in the enclosing region: its actuals name
-- the enclosing objects even when the block's ports have the same names,
-- and an inout port converted both ways is driven by the block alone.
-- nvc 1.23.1: x = a, w = v(0) & v(1), y = a.
entity bpm is
  port (a : in bit; v : in bit_vector(1 downto 0); x : out bit;
        y : out bit; w : out bit_vector(1 downto 0));
end entity;

architecture rtl of bpm is
  function inv (b : bit) return bit is
  begin
    return not b;
  end function;
  signal s : bit;
begin
  -- x => x: the entity's port x.
  b1 : block
    port (x : out bit);
    port map (x => x);
  begin
    x <= a;
  end block;

  -- v(0) => v(1): pieces of the entity's port v.
  b2 : block
    port (v : in bit_vector(1 downto 0));
    port map (v(0) => v(1), v(1) => v(0));
  begin
    w <= v;
  end block;

  -- p is driven by the block; s by inv(p); p is read as inv(s).
  b3 : block
    port (p : inout bit);
    port map (inv(p) => inv(s));
  begin
    p <= a;
    y <= p;
  end block;
end architecture;
