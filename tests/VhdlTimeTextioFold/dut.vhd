-- -synth folds (#4805, #4792): TIME operations scaled to femtoseconds, and
-- a run-once process through std.textio lines.  Every output is TRUE (nvc).
use std.textio.all;

entity dut is
  port (t_eq, t_cst, t_lit, t_gt, t_sum, t_mul : out boolean;
        t_div : out integer;
        txt_ok : out boolean);
end entity;

architecture rtl of dut is
  constant T : time := 10 ns;
begin
  t_eq  <= ns = 1000 ps;
  t_cst <= T = 10000 ps;
  t_lit <= 1 ns = 1000 ps;
  t_gt  <= 1 us > 999 ns;
  t_sum <= 1 ns + 2 ps = 1002 ps;
  t_mul <= T * 3 = 30 ns;
  t_div <= T / 1 ps;

  text_round_trip : process (all) is
    file f : text;
    variable l : line;
    variable s : string(1 to 3);
    variable c : character;
    variable good : boolean;
  begin
    file_open(f, "lines.txt", write_mode);
    write(l, string'("abc"));
    write(l, 'd');
    writeline(f, l);
    file_close(f);
    file_open(f, "lines.txt", read_mode);
    readline(f, l);
    read(l, s);
    read(l, c);
    read(l, c, good);
    txt_ok <= s = "abc" and c = 'd' and not good and endfile(f);
    file_close(f);
    deallocate(l);
  end process;
end architecture;
