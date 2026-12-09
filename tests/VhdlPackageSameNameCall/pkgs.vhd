-- A package function that calls another package's function of its own
-- name keeps that binding (it was rebound to itself, and evaluating it
-- recursed until the stack ran out).
package pa is
  function g return integer;
end package;
package body pa is
  function g return integer is begin return 1; end function;
end package body;

package pb is
  function g return integer;
end package;
package body pb is
  function g return integer is begin return work.pa.g; end function;
end package body;

entity top is
  port (o : out integer);
end entity;
architecture rtl of top is
begin
  o <= work.pb.g;
end architecture;
