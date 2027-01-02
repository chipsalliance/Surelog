-- A testbench of time and real values (Surelog #5056): time arithmetic,
-- now, the images of values in reports, implicit initial values, a record
-- of a real element, and a clock of a constant period.
entity tb is
end;

architecture sim of tb is
  constant PERIOD : time := 10 ns;
  constant HALF : time := PERIOD / 2;
  type state is (Idle, Run, Done);
  type sample is record
    at : time;
    level : real;
  end record;
  type samples is array (0 to 1) of sample;
  constant ZERO : sample := (0 fs, 0.0);
  subtype unit_real is real range 0.0 to 1.0;
  signal clk : bit := '0';
  signal st : state := Idle;
  signal level : real := 0.25;
  signal stamp : time := 0 fs;
  signal dl : delay_length;
  signal u : unit_real;
  signal log : samples := (others => ZERO);
  signal ticks : natural := 0;
begin
  clk <= not clk after HALF;

  count : process (clk)
  begin
    if clk = '1' then
      ticks <= ticks + 1;
    end if;
  end process;

  stim : process
    variable t0, t1 : time;
    variable r : real;
    variable i : integer := 7;
    variable n : natural;
    variable s : sample;
  begin
    report "defaults " & time'image(t0) & " " & real'image(r) & " " &
      time'image(dl) & " " & real'image(u);
    t0 := now;
    wait for HALF + 2 * 1 ns - 1 ps;
    t1 := now;
    report "elapsed " & time'image(t1 - t0) & " = " &
      integer'image((t1 - t0) / 1 ps) & " ps";
    r := real(i) / 2.0 + 0.125;
    n := integer(r * 4.0);
    report "r " & real'image(r) & " n " & integer'image(n) & " rounded " &
      integer'image(integer(2.5)) & " " & integer'image(integer(-2.5));
    report "scaled " & time'image(PERIOD * 0.25) & " " &
      time'image(3 fs * 0.5) & " " & time'image(abs (t0 - t1));
    level <= level * 3.0 - 1.0;
    stamp <= now + PERIOD;
    st <= Run;
    s := (now, 0.1 + 0.2);
    log(1) <= s;
    wait for PERIOD;
    report "level " & real'image(level) & " stamp " & time'image(stamp) &
      " state " & state'image(st) & " clk " & bit'image(clk) & " ticks " &
      integer'image(ticks);
    report "sample " & time'image(log(1).at) & " " &
      real'image(log(1).level) & " " & boolean'image(log(0) = log(1)) &
      " " & boolean'image(level < 0.0);
    wait for 1 us;
    st <= Done;
    wait for 0.5 ns;
    report state'image(st) & " at " & to_string(now) & " " &
      boolean'image(now > 1 us) & " ticks " & to_string(ticks);
    std.env.finish;
  end process;
end;
