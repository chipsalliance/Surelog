-- An object of a protected type is elaborated where it is declared; the
-- type's protected body must be elaborated before it (LRM 2008 14.4.2).
-- nvc: "cannot declare instance of protected type ... before its body has
-- been elaborated" at each line marked Error.
package cnt_pkg is
  type counter is protected
    procedure bump;
    impure function value return natural;
  end protected;
  shared variable early : counter;          -- Error: the body is in the package body
end package;

package body cnt_pkg is
  shared variable before : counter;         -- Error: before the body
  type counter is protected body
    variable n : natural := 0;
    procedure bump is
    begin
      n := n + 1;
    end procedure;
    impure function value return natural is
    begin
      return n;
    end function;
  end protected body;
  shared variable late : counter;           -- OK
end package body;

-- Another package's protected type: its body is elaborated first.
use work.cnt_pkg.all;
package user_pkg is
  shared variable shared_cnt : counter;     -- OK
end package;

entity dut is
end entity;

architecture rtl of dut is
  type local_t is protected
    procedure set(v : integer);
  end protected;
  shared variable a1 : local_t;             -- Error: before the body
  type local_t is protected body
    variable x : integer := 0;
    procedure set(v : integer) is
    begin
      x := v;
    end procedure;
  end protected body;
  shared variable a2 : local_t;             -- OK
begin
  process
    type proc_t is protected
      procedure tick;
    end protected;
    variable p1 : proc_t;                   -- Error: before the body
    type proc_t is protected body
      variable t : natural := 0;
      procedure tick is
      begin
        t := t + 1;
      end procedure;
    end protected body;
    variable p2 : proc_t;                   -- OK
  begin
    p2.tick;
    wait;
  end process;
end architecture;
