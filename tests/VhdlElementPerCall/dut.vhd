-- #4815: an object or a subtype declared x'element, x an unconstrained
-- formal or port whose element is unconstrained, has the element subtype
-- of the actual: its 'length, 'left, ... are those of x(x'left).
library ieee;
use ieee.std_logic_1164.all;
package types is
  type arr is array (natural range <>) of std_logic_vector;
end;
library ieee;
use ieee.std_logic_1164.all;
use work.types.all;
entity sub is
  port (p : in arr; n : out natural);
end;
architecture a of sub is
  signal s : p'element;
begin
  n <= s'length + p'element'length;
end;
library ieee;
use ieee.std_logic_1164.all;
use work.types.all;
entity dut is
  port (check_1, check_2, check_3, check_4, check_5, check_6, check_7 : out boolean);
end;
architecture a of dut is
  function clen (x : arr) return natural is
    constant c : x'element := (others => '0');
  begin
    return c'length;
  end;
  function vlen (x : arr) return natural is
    variable c : x'element;
  begin
    return c'length;
  end;
  function elen (x : arr) return natural is
  begin
    return x'element'length;
  end;
  function tlen (x : arr) return natural is
    subtype t is x'element;
  begin
    return t'length;
  end;
  function bounds (x : arr) return integer is
    variable c : x'element;
  begin
    return 100 * c'left + 10 * c'right + c'high - c'low;
  end;
  function up (x : arr) return boolean is
    variable c : x'element;
  begin
    return c'ascending;
  end;
  constant k : arr(0 to 1)(5 downto 0) := ("000000", "111111");
  constant u : arr(1 to 2)(2 to 4) := ("000", "111");
  signal sn : natural;
begin
  i : entity work.sub port map (p => k, n => sn);
  check_1 <= clen(k) = 6 and clen(u) = 3;
  check_2 <= vlen(k) = 6 and vlen(u) = 3;
  check_3 <= elen(k) = 6 and elen(u) = 3;
  check_4 <= tlen(k) = 6 and tlen(u) = 3;
  check_5 <= bounds(k) = 505 and bounds(u) = 242;
  check_6 <= not up(k) and up(u);
  check_7 <= sn = 12;
end;
