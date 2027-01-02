-- No predefined logical operator takes a BOOLEAN and a STD_ULOGIC or BIT
-- (LRM 2008 9.2.2).  nvc: "no matching operator ..." at each line marked
-- Error; `?? s` is a BOOLEAN, and a design's own operator is used.
library ieee;
use ieee.std_logic_1164.all;
entity mixed is
  port (clk, s : in std_logic; b : in bit; y : out std_logic);
end entity;
architecture rtl of mixed is
begin
  process (clk) is
  begin
    if falling_edge(clk) and s then         -- Error
      y <= '1';
    end if;
    if s or rising_edge(clk) then           -- Error
      y <= '0';
    end if;
    if (clk = '1') xor b then               -- Error
      y <= 'X';
    end if;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
entity ok is
  port (clk, s : in std_logic; y : out std_logic);
end entity;
architecture rtl of ok is
  function "and" (l : boolean; r : std_ulogic) return boolean is
  begin
    return l and r = '1';
  end function;
begin
  process (clk) is
  begin
    if falling_edge(clk) and (?? s) then    -- OK: ?? s is a BOOLEAN
      y <= '1';
    end if;
    if rising_edge(clk) and s then          -- OK: the architecture's "and"
      y <= '0';
    end if;
    y <= clk and s;                         -- OK: STD_ULOGIC operands
  end process;
end architecture;
