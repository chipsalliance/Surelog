-- #4800: a test-bench process passing an individual association to an out
-- formal writes the elements' targets.  Its own variables: dropped.  A port:
-- kept.
entity dut is
  port (o : out bit; o1, o0 : out bit);
end;
architecture a of dut is
  procedure p (res : out bit_vector) is
  begin
    res := (res'range => '1');
  end p;
  procedure q (signal res : out bit_vector) is
  begin
    res <= (res'range => '1');
  end q;
begin
  o <= '1';
  process
    variable r : bit_vector(3 downto 0);
    variable rx : bit;
  begin
    p(res(1 to 4) => r, res(0) => rx);
    wait for 1 ns;
  end process;
  process
  begin
    q(res(1) => o1, res(0) => o0);
    wait for 1 ns;
  end process;
end;
