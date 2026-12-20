-- A type conversion on the formal side of an output association with a
-- SystemVerilog module's port, b_t(o) => r1 (LRM 6.5.7.1, #4760): the
-- port drives a net of its own type, whose conversion drives r1.  Every
-- check is TRUE.
use work.spk.all;
entity top2 is
  port (d : in bit; check_1, check_2 : out boolean);
end entity;
architecture rtl of top2 is
  component svsub is
    port (i : in bit; o : out a_t);
  end component;
  type b_t is record
    y : bit;
    x : bit;
  end record;
  signal r1 : b_t;
  signal r2 : a_t;
begin
  u1 : svsub port map (i => d, b_t(o) => r1);
  u2 : svsub port map (i => d, o => r2);
  check_1 <= r1.x = d and r1.y = not d;
  check_2 <= r2.x = d and r2.y = not d;
end architecture;
