-- User-defined operator overloads (chipsalliance/Surelog#4704): `a op b`
-- and `op a` call the function of the design that declares the operator
-- for the operands' types -- a func_call bound to it, the operands its
-- arguments in order -- and the predefined (or ieee) operator otherwise.
--   * binary on a record ("=", "and" with a std_logic), on a subtype of the
--     record, on an enumeration and its subtype ("+" with an integer), on
--     an array of std_logic ("or" with a std_logic);
--   * unary on a record ("not") and on an enumeration ("-");
--   * visible by `use work.p.all`, by `use work.q."xor"`, and declared in
--     the architecture itself ("<");
--   * the predefined operator where no overload fits: record = record,
--     enumeration = and <, std_logic_1164's "and" and "not".
-- Oracle: nvc 1.23.1 (a = v = '1', s = '0', t = run, w = "01").
library ieee;
use ieee.std_logic_1164.all;
package p is
  type r is record a : std_logic; v : std_logic; end record;
  subtype rs is r;
  type st is (idle, run, done);
  subtype st_lo is st range idle to run;
  type word is array (1 downto 0) of std_logic;
  function "=" (x : r; y : std_logic) return boolean;
  function "and" (x : r; y : std_logic) return std_logic;
  function "not" (x : r) return r;
  function "+" (x : st; n : integer) return st;
  function "-" (x : st) return st;
  function "or" (x : word; y : std_logic) return word;
end package;
package body p is
  function "=" (x : r; y : std_logic) return boolean is
  begin
    return x.v = y;
  end function;
  function "and" (x : r; y : std_logic) return std_logic is
  begin
    return x.v and y;
  end function;
  function "not" (x : r) return r is
  begin
    return (a => not x.a, v => x.a);
  end function;
  function "+" (x : st; n : integer) return st is
  begin
    if n = 0 or x = done then
      return x;
    end if;
    return st'succ(x);
  end function;
  function "-" (x : st) return st is
  begin
    if x = idle then
      return done;
    end if;
    return st'pred(x);
  end function;
  function "or" (x : word; y : std_logic) return word is
  begin
    return (x(1) or y, x(0) and y);
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.p.r;
package q is
  function "xor" (x, y : r) return std_logic;
end package;
package body q is
  function "xor" (x, y : r) return std_logic is
  begin
    return x.a xor y.v;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.p.all;
use work.q."xor";
entity opov is
  port (a, v, s : in std_logic;
        t : in st;
        w : in word;
        o_eq, o_eqs, o_lt : out boolean;
        o_and, o_xor : out std_logic;
        o_not : out r;
        o_add, o_addl, o_neg : out st;
        o_or : out word;
        p_req, p_eeq, p_elt : out boolean;
        p_and, p_not : out std_logic);
end entity;
architecture rtl of opov is
  function "<" (x, y : r) return boolean is
  begin
    return x.v = '0' and y.v = '1';
  end function;
  signal c : r;
  signal cs : rs;
  signal tl : st_lo;
begin
  c <= (a => a, v => v);
  cs <= (a => s, v => s);
  tl <= idle;
  -- user overloads
  o_eq <= c = '1';
  o_eqs <= cs = s;
  o_and <= c and s;
  o_xor <= c xor cs;
  o_not <= not c;
  o_add <= t + 1;
  o_addl <= tl + 1;
  o_neg <= - t;
  o_or <= w or s;
  o_lt <= cs < c;
  -- predefined (or ieee) operators
  p_req <= c = cs;
  p_eeq <= t = idle;
  p_elt <= t < done;
  p_and <= a and s;
  p_not <= not s;
end architecture;

-- An overload whose result type is not the one the context requires does
-- not hide the predefined operator (LRM 12.5, #4717): a condition requires
-- boolean, an assignment its target's type, an operand of a predefined
-- arithmetic or logical operator the type that operator returns.  In the
-- bodies below, `L = R` and `a + b` are the predefined operators; bound to
-- the overloads, the functions called themselves without end.
-- Oracle: nvc 1.23.1, with x = y = '1', n = 2, m = 3, a = '1', b = s = '0':
-- r_eq = r_cond = '1', r_add = '0', r_eqb = r_neb = true, r_int = 6,
-- r_ne = '1', r_nen = '0'; with av = "0010", q.a = '1': r_or1 = '0',
-- r_or2 = '0'.
library ieee;
use ieee.std_logic_1164.all;
package pc is
  type rc is record a : std_logic; end record;
  function "or" (x : std_logic; y : rc) return std_logic;
  function "=" (L : bit; R : bit) return bit;
  function "+" (a, b : integer) return bit;
  function "/=" (L, R : std_logic) return std_logic;
end package;
package body pc is
  function "or" (x : std_logic; y : rc) return std_logic is
  begin
    return x xor y.a;
  end function;
  function "=" (L : bit; R : bit) return bit is
  begin
    if L = R then
      return '1';
    else
      return '0';
    end if;
  end function;
  function "+" (a, b : integer) return bit is
    variable d : integer := 0;
  begin
    d := a + b + d;
    if (d > 0) then
      return '0';
    end if;
    return '1';
  end function;
  function "/=" (L, R : std_logic) return std_logic is
  begin
    if (L /= R) then
      return '1';
    end if;
    return '0';
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.pc.all;
entity opres is
  port (x, y : in bit;
        n, m : in integer;
        a, b, s : in std_logic;
        r_eq, r_cond, r_add : out bit;
        r_eqb : out boolean;
        r_int : out integer;
        r_ne, r_nen : out std_logic;
        r_neb : out boolean;
        av : in std_logic_vector(3 downto 0);
        q : in rc;
        r_or1, r_or2 : out std_logic);
end entity;
architecture rtl of opres is
begin
  -- the overloads
  r_eq <= x = y;
  r_add <= n + m;
  r_ne <= (s /= '1') and (a /= b);
  r_nen <= not ((not a) /= '1');
  -- an element of a std_logic_vector is a std_logic (#4715): the overload
  -- of "or" with a record, and the predefined "not" of what it returns
  r_or1 <= av(1) or q;
  r_or2 <= not ((not av(1)) or q);
  -- the predefined operators
  r_eqb <= x = y;
  r_cond <= '1' when x = y else '0';
  r_int <= n + m + 1;
  r_neb <= s /= '1';
end architecture;
