-- -synth: a statement using `now` or a wait is dropped only when nothing
-- the design observes depends on it (#4700).  Kept, for the consumer to
-- report: what writes a port, a signal something kept reads, or a variable.
-- Dropped with a warning: test bench processes whose signals nothing
-- synthesizable reads.
package p is
  procedure pulse(signal s : out bit);
end package;
package body p is
  -- A wait in a procedure: its body writes the signal formal, kept.
  procedure pulse(signal s : out bit) is
  begin
    s <= '1';
    wait for 1 ns;
    s <= '0';
  end procedure;
end package body;

use work.p.all;
entity top is
  port (a : in bit;
        check_1, late : out boolean;
        z, clk_out, q2, p_out : out bit);
end entity;
architecture rtl of top is
  signal s1 : integer := 1;
  signal clk : bit := '0';
  signal ck2 : bit := '0';
  signal tbonly, tbmsg : bit := '0';
  signal osc : bit := '0';
begin
  -- GhdlVests tc81: the if writes check_1, kept with T1 and `now`.
  tc81 : process (all)
    variable t1 : time := now;
  begin
    check_1 <= true;
    t1 := now;
    if not (s1 = 1 and t1 = now) then
      check_1 <= false;
    end if;
  end process;
  -- `now` in an expression driving a port.
  process (a) begin
    late <= now > 10 ns;
  end process;
  -- A timed-wait process driving a port: kept.
  clkp : process begin
    clk_out <= '0';
    wait for 5 ns;
    clk_out <= '1';
    wait for 5 ns;
  end process;
  -- A timed-wait process driving a signal the design reads: kept.
  clkgen : process begin
    clk <= not clk;
    wait for 5 ns;
  end process;
  process (clk) begin
    if clk'event and clk = '1' then z <= a; end if;
  end process;
  -- An oscillator the design reads: kept.
  ck2 <= not ck2 after 5 ns;
  q2 <= ck2;
  -- A procedure that waits, called from a process.
  process begin
    pulse(p_out);
    wait on a;
  end process;
  -- Test bench only: tbonly and tbmsg are read by nothing kept, dropped.
  tb : process begin
    tbmsg <= '1';
    wait for 10 ns;
    tbmsg <= '0';
    wait;
  end process;
  mon : process begin
    tbonly <= tbmsg;
    wait for 1 ns;
  end process;
  osc <= not osc after 5 ns;
end architecture;
