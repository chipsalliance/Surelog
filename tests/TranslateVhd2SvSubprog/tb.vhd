-- Subprograms of a testbench, translated by -vhd2sv (Surelog #5056):
-- overloading, recursion, out and inout formals, defaults and named
-- association, signal formals of a procedure that waits or drives them,
-- unconstrained formals and values, and a concurrent procedure call.
package tb_pkg is
  function twice(x : integer) return integer;
  procedure pulse(signal s : out bit; constant d : in time);
end;

package body tb_pkg is
  function twice(x : integer) return integer is
  begin
    return 2 * x;
  end;

  procedure pulse(signal s : out bit; constant d : in time) is
  begin
    s <= '1';
    wait for d;
    s <= '0';
  end;
end;

use work.tb_pkg.all;

entity tb is
end;

architecture sim of tb is
  type rec is record
    a : integer;
    b : bit;
  end record;

  signal clk  : bit := '0';
  signal stop : boolean := false;
  signal cnt  : integer := 0;
  signal p    : bit := '0';
  signal a4   : bit_vector(3 downto 0) := "0011";
  signal w8   : bit_vector(0 to 7) := "10110000";

  function add(a, b : integer) return integer is
  begin
    return a + b;
  end;

  function add(a : bit_vector; b : integer) return integer is
    variable r : integer := b;
  begin
    for i in a'range loop
      if a(i) = '1' then
        r := r + 1;
      end if;
    end loop;
    return r;
  end;

  function fact(n : integer) return integer is
  begin
    if n <= 1 then
      return 1;
    end if;
    return n * fact(n - 1);
  end;

  function rev(x : bit_vector) return bit_vector is
    variable r : bit_vector(x'range);
  begin
    for i in x'range loop
      r(i) := x(x'left + x'right - i);
    end loop;
    return r;
  end;

  function sub(a : integer; b : integer := 1) return integer is
  begin
    return a - b;
  end;

  impure function count return integer is
  begin
    return cnt;
  end;

  procedure swap(x, y : inout integer) is
    variable t : integer;
  begin
    t := x;
    x := y;
    y := t;
  end;

  procedure mk(a : integer; b : bit; variable r : out rec) is
  begin
    r.a := a;
    r.b := b;
    if a > 10 then
      return;
    end if;
    r.a := a * 2;
  end;

  procedure clkgen(signal c : out bit; signal st : in boolean;
                   constant period : time) is
  begin
    while not st loop
      c <= '1';
      wait for period / 2;
      c <= '0';
      wait for period / 2;
    end loop;
    wait;
  end;

  procedure waitn(signal c : in bit; n : natural) is
  begin
    for i in 1 to n loop
      wait until c = '1';
    end loop;
  end;
begin
  clkgen(clk, stop, 10 ns);

  process
  begin
    wait until clk = '1';
    cnt <= cnt + 1;
  end process;

  process
    variable x, y : integer := 3;
    variable r1, r2 : rec;
    variable c4 : bit_vector(3 downto 0);
    variable c8 : bit_vector(0 to 7);
  begin
    y := 8;
    swap(x, y);
    report "add " & integer'image(add(x, y)) & " " & integer'image(add(a4, 2))
      & " fact " & integer'image(fact(x)) & " swap " & integer'image(x);
    mk(b => '1', a => 4, r => r1);
    mk(20, '0', r2);
    report "mk " & integer'image(r1.a) & " " & bit'image(r1.b) & " "
      & integer'image(r2.a) & " sub " & integer'image(sub(b => 3, a => 10))
      & " " & integer'image(sub(7)) & " twice " & integer'image(twice(x));
    c4 := rev(a4);
    c8 := rev(w8);
    report "rev " & to_string(c4) & " " & to_string(c8);
    waitn(clk, 3);
    report "count " & integer'image(count);
    pulse(p, 4 ns);
    report "pulse " & bit'image(p);
    waitn(clk, 2);
    report "count " & integer'image(count);
    stop <= true;
    wait;
  end process;
end;
