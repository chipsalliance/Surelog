-- A type mark that is no other type than the typespec it denotes records no
-- family on that (shared) typespec.

-- 1. A generic type: the second instance of the generic package binds its
--    calls of the generic function f to its actual.
package gp is
  generic (type T; function f (a : T) return integer);
  function g (a : T) return integer;
end package;

package body gp is
  function g (a : T) return integer is
  begin
    return f(a) + 1;
  end function;
end package body;

package funcs is
  function dbl (a : integer) return integer;
  function tpl (a : integer) return integer;
end package;

package body funcs is
  function dbl (a : integer) return integer is
  begin
    return 2 * a;
  end function;

  function tpl (a : integer) return integer is
  begin
    return 3 * a;
  end function;
end package body;

use work.funcs.all;
package p1 is new work.gp generic map (T => integer, f => dbl);

use work.funcs.all;
package p2 is new work.gp generic map (T => integer, f => tpl);

-- 2. X'subtype of a generic: rsz(u, N) of a positive N binds to the uv
--    overload, not to the first one.
package rsz_pkg is
  type sv is array (natural range <>) of bit;
  type uv is array (natural range <>) of bit;
  function rsz (a : sv; n : natural) return sv;
  function rsz (a : uv; n : natural) return uv;
end package;

package body rsz_pkg is
  function rsz (a : sv; n : natural) return sv is
    variable r : sv(n - 1 downto 0) := (others => a(a'left));
  begin
    return r;
  end function;

  function rsz (a : uv; n : natural) return uv is
    variable r : uv(n - 1 downto 0) := (others => '0');
  begin
    r(a'length - 1 downto 0) := a;
    return r;
  end function;
end package body;

use work.rsz_pkg.all;

entity sub is
  generic (W : positive; N : positive := 2 * W; K : W'subtype := 1);
  port (a : in bit_vector(W - 1 downto 0);
        y : out bit_vector(N - 1 downto 0));
end entity;

architecture rtl of sub is
begin
  y <= bit_vector(rsz(uv(a), N));
end architecture;

use work.p1;
use work.p2;

entity top is
  port (a : in integer range 0 to 15;
        b : in bit_vector(7 downto 0);
        y : out bit_vector(11 downto 0);
        c1, c2 : out boolean);
end entity;

architecture test of top is
begin
  c1 <= p1.g(a) = 2 * a + 1;
  c2 <= p2.g(a) = 3 * a + 1;
  u : entity work.sub generic map (W => 8, N => 12) port map (b, y);
end architecture;
