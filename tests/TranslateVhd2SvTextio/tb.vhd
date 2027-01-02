-- std.textio in a testbench, translated by -vhd2sv (Surelog #5056): WRITE
-- of each kind of value, justified, in a field, of digits and of a unit;
-- WRITELINE to OUTPUT and to a file; READLINE, READ and ENDFILE of a
-- file; std_logic values; a line's 'LENGTH, .ALL, NEW and NULL.
library ieee;
use ieee.std_logic_1164.all;
use std.textio.all;

entity tb is
end;

architecture sim of tb is
  type state is (Idle, Run);
begin
  process
    file fo : text open write_mode is "tb_out.txt";
    file fi : text;
    variable l : line;
    variable i, j, n : integer;
    variable b : bit;
    variable v : bit_vector(3 downto 0);
    variable sl : std_logic_vector(3 downto 0);
    variable ok, bo : boolean;
    variable s : string(1 to 4);
    variable r : real;
  begin
    write(l, string'("int "));
    write(l, 42);
    write(l, ' ');
    write(l, -7, right, 5);
    write(l, '|');
    write(l, 12, left, 5);
    write(l, '|');
    writeline(output, l);
    write(l, true);
    write(l, ' ');
    write(l, bit'('1'));
    write(l, ' ');
    write(l, bit_vector'("1010"));
    write(l, ' ');
    write(l, std_logic_vector'("01XZ"));
    write(l, ' ');
    hwrite(l, bit_vector'("10101111"));
    write(l, ' ');
    write(l, state'image(Run));
    writeline(output, l);
    write(l, 1.5);
    write(l, ' ');
    write(l, 3.14159, digits => 2);
    write(l, ' ');
    write(l, 10 ns);
    write(l, ' ');
    write(l, 1500 ps);
    write(l, ' ');
    write(l, 40 ns, unit => ps);
    write(l, ' ');
    write(l, 123, field => 6);
    writeline(output, l);
    write(l, string'("to the file"));
    writeline(fo, l);
    write(fo, string'("no new line"));
    file_close(fo);

    l := new string'("abc");
    report "new " & l.all & " " & integer'image(l'length);
    l := null;
    report "null " & boolean'image(l = null);

    file_open(fi, "data.txt", read_mode);
    readline(fi, l);
    read(l, i);
    read(l, j);
    read(l, b);
    read(l, v);
    read(l, bo);
    read(l, s);
    read(l, r);
    report integer'image(i) & " " & integer'image(j) & " " & bit'image(b)
      & " " & to_string(v) & " " & boolean'image(bo) & " [" & s & "] "
      & real'image(r);
    read(l, i, ok);
    report "after " & boolean'image(ok) & " " & integer'image(l'length);
    readline(fi, l);
    read(l, sl);
    report "sl " & to_string(sl) & " rest [" & l.all & "]";
    n := 0;
    while not endfile(fi) loop
      readline(fi, l);
      n := n + 1;
      report "line " & integer'image(n) & " " & integer'image(l'length);
    end loop;
    file_close(fi);
    wait;
  end process;
end;
