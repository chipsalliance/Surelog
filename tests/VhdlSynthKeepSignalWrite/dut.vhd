-- -synth: a statement using simulation-only state (an access object, a
-- shared protected variable) is dropped only when it writes no signal.
-- take_new and take_shared write their signal formal s: they are kept, with
-- the state they use, so that a consumer sees what drives z1 and z2.
-- A variable assigned from simulation-only state keeps its statement too:
-- the signal it later drives (z5) would read a value nobody wrote.
-- count only updates simulation-only state: its statements are dropped.
package p is
  type int_ptr is access integer;
  type store_t is protected
    impure function next_id return natural;
    procedure bump;
  end protected;
  procedure take_new(signal s : out natural; n : natural);
  procedure take_shared(signal s : out natural; n : natural);
  procedure count(n : natural);
end package;

package body p is
  type store_t is protected body
    variable cnt : natural := 0;
    impure function next_id return natural is
    begin
      cnt := cnt + 1;
      return cnt;
    end function;
    procedure bump is
    begin
      cnt := cnt + 1;
    end procedure;
  end protected body;
  -- After the body: a shared variable of the package declaration would be
  -- elaborated before it (LRM 14.4.2).
  shared variable store : store_t;

  procedure take_new(signal s : out natural; n : natural) is
    variable q : int_ptr;
  begin
    q := new integer'(n);
    s <= q.all;
    deallocate(q);
  end procedure;

  procedure take_shared(signal s : out natural; n : natural) is
  begin
    s <= n + store.next_id;
  end procedure;

  procedure count(n : natural) is
    variable c : int_ptr;
  begin
    c := new integer'(n);
    deallocate(c);
    store.bump;
  end procedure;
end package body;

use work.p.all;
entity top is
  port (a : in natural range 0 to 15;
        z1, z2, z3, z4, z5 : out natural);
end entity;
architecture rtl of top is
begin
  process (a) begin take_new(z1, a); end process;
  process (a) begin take_shared(z2, a); end process;
  -- A process's own access object driving a port directly.
  process (a)
    variable r : int_ptr;
  begin
    r := new integer'(a);
    z4 <= r.all;
    deallocate(r);
  end process;
  -- Through a variable.
  process (a)
    variable p : int_ptr;
    variable v : natural;
  begin
    p := new integer'(a);
    v := p.all;
    deallocate(p);
    z5 <= v;
  end process;
  -- Simulation-only state only: dropped with UH0720 warnings.
  process (a)
    variable d : int_ptr;
  begin
    d := new integer'(a);
    deallocate(d);
    count(a);
    z3 <= a;
  end process;
end architecture;
