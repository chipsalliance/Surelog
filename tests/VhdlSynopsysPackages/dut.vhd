-- The Synopsys packages, compiled into library ieee: every call and
-- operator below binds to its body in the precompiled IEEE library.
library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_arith.all;
use ieee.std_logic_misc.all;
use ieee.std_logic_textio.all;

entity arith_u is
  port (a, b : in  std_logic_vector(7 downto 0);
        sum  : out std_logic_vector(7 downto 0);
        lt   : out boolean;
        n    : out integer range 0 to 255;
        anyb : out std_logic);
end;

library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_unsigned.all;
use ieee.std_logic_misc.all;

architecture rtl of arith_u is
begin
  sum  <= a + b;            -- std_logic_unsigned."+"
  lt   <= a < b;            -- std_logic_unsigned."<" hides the predefined one
  n    <= conv_integer(a);  -- std_logic_unsigned.conv_integer
  anyb <= or_reduce(b);     -- std_logic_misc.or_reduce
end;

library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_arith.all;

entity arith_s is
  port (a    : in  signed(7 downto 0);
        b    : in  unsigned(3 downto 0);
        prod : out signed(12 downto 0);
        ext8 : out std_logic_vector(11 downto 0);
        c    : out std_logic_vector(7 downto 0));
end;

architecture rtl of arith_s is
begin
  prod <= a * signed('0' & b);                 -- std_logic_arith."*"
  ext8 <= sxt(std_logic_vector(a), 12);        -- std_logic_arith.sxt
  c    <= conv_std_logic_vector(-3, 8);        -- std_logic_arith
end;

library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_signed.all;

entity arith_sg is
  port (a, b : in  std_logic_vector(7 downto 0);
        lt   : out boolean);
end;

architecture rtl of arith_sg is
begin
  lt <= a < b;              -- std_logic_signed."<": a signed comparison
end;
