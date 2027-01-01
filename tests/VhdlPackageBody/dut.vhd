-- A package that declares a subprogram, a deferred constant or a protected
-- type has a body (LRM 4.8).  nvc 1.23.1 elaborates no design that uses
-- one without it ("missing body for package"); the marked use clauses name
-- such packages, the rest is legal.
package needs_fn is
  function f (x : integer) return integer;
end package;

package needs_const is
  constant c : integer;
end package;

package plain is
  constant k : integer := 3;
  type state_t is (idle, run);
end package;

package has_body is
  function g (x : integer) return integer;
end package;

package body has_body is
  function g (x : integer) return integer is
  begin
    return x + 1;
  end function;
end package body;

-- Declared but used by nothing the design elaborates.
package unused is
  function h return integer;
end package;

use work.needs_fn.all;                                          -- error
use work.needs_const.all;                                       -- error
use work.plain.all;
use work.has_body.all;

entity dut is
  port (o : out integer);
end entity;

architecture rtl of dut is
begin
  o <= k + g(1);
end architecture;
