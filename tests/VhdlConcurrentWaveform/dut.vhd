-- A concurrent signal assignment that a cont_assign cannot hold is its
-- process of LRM 11.6, built as `process (the signals it reads)` is (an
-- initial when it reads none), which keeps its waveform elements, its
-- delay mechanism and the delay of each branch (#5059).  A value with one
-- delay or none stays a cont_assign.
entity dut is
  port (e, p : in bit; a, b, c, f, g, h, k : out bit);
end entity;

architecture rtl of dut is
  signal clk : bit;
begin
  -- cont_assign, of its delay
  clk <= not clk after 5 ns;
  -- process: a waveform of two elements
  a <= '1', '0' after 20 ns;
  -- process: transport
  b <= transport p after 2 ns;
  -- process: a reject time
  c <= reject 1 ns inertial p after 3 ns;
  -- process: branches of different delays
  f <= '1' after 4 ns when e = '1' else '0' after 6 ns;
  -- cont_assign: branches of the same delay
  g <= '1' after 4 ns when e = '1' else '0' after 4 ns;
  -- cont_assign: inertial, the default
  h <= inertial p after 3 ns;
  -- cont_assign
  k <= p;
end architecture;
