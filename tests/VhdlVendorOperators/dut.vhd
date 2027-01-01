-- A relational operator of std_logic_unsigned, std_logic_signed or
-- numeric_bit_unsigned compares the NUMBERS the bits stand for: with
-- a = x"07" and b = "0111", `a = b` holds (nvc 1.23.1).  The predefined "="
-- on the same std_logic_vector operands compares the arrays and is FALSE
-- for operands of different lengths (LRM 9.2.3).  The overload is a call
-- of the package function, the predefined operator an operation (#5033).
-- Its forms with an INTEGER are UNSIGNED(L) op R, SIGNED(L) op R: those
-- operations, the integer truncated as std_logic_arith does (`a = 7`).
-- numeric_std_unsigned's, std_logic_arith's and std_logic_signed's
-- arithmetic stay the operations for now (the reader does not read them
-- right as calls: uhdm2rtlil#2576, #2577, #2568).
library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_unsigned.all;
entity rel_u is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0);
        y : out std_logic_vector(6 downto 0));
end;
architecture r of rel_u is begin
  y(0) <= '1' when a = b else '0';
  y(1) <= '1' when a /= b else '0';
  y(2) <= '1' when a < b else '0';
  y(3) <= '1' when a <= b else '0';
  y(4) <= '1' when a > b else '0';
  y(5) <= '1' when a >= b else '0';
  y(6) <= '1' when a = 7 else '0';
end;

library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_signed.all;
entity rel_s is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0); y : out std_logic);
end;
architecture r of rel_s is begin
  y <= '1' when a < b else '0';
end;

library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std_unsigned.all;
entity rel_nsu is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0); y : out std_logic);
end;
architecture r of rel_nsu is begin
  y <= '1' when a = b else '0';
end;

library ieee; use ieee.numeric_bit_unsigned.all;
entity rel_nbu is
  port (a : in bit_vector(7 downto 0); b : in bit_vector(3 downto 0); y : out bit);
end;
architecture r of rel_nbu is begin
  y <= '1' when a >= b else '0';
end;

-- std_logic_arith: UNSIGNED >= INTEGER compares CONV_SIGNED(R, L'length + 1),
-- the integer truncated (unsigned("0100") >= 16#59903498# holds, nvc):
-- still the operation, ri truncated as the package truncates it.
library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_arith.all;
entity rel_a is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0); ge, lt : out boolean);
end;
architecture r of rel_a is begin
  ge <= unsigned(l4) >= ri;
  lt <= unsigned(l4) < ri;
end;

-- std_logic_signed's arithmetic on std_logic_vector is signed: still the
-- signed operations (the "+" / "-" calls read as 0, uhdm2rtlil#2568);
-- std_logic_unsigned's arithmetic the operations.
library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_signed.all;
entity arith_s is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0);
        s, d, n, ab, si : out std_logic_vector(7 downto 0); m : out std_logic_vector(11 downto 0));
end;
architecture r of arith_s is begin
  s <= a + b;
  d <= a - b;
  m <= a * b;
  n <= - a;
  ab <= abs a;
  si <= a + 3;
end;
library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_unsigned.all;
entity arith_u is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0);
        s : out std_logic_vector(7 downto 0));
end;
architecture r of arith_u is begin
  s <= a + b;
end;

-- No vendor package: the predefined "=", an operation.
library ieee; use ieee.std_logic_1164.all;
entity rel_p is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0); y : out std_logic);
end;
architecture r of rel_p is begin
  y <= '1' when a = b else '0';
end;

library ieee; use ieee.std_logic_1164.all;
entity dut is
  port (a : in std_logic_vector(7 downto 0); b : in std_logic_vector(3 downto 0);
        ba : in bit_vector(7 downto 0); bb : in bit_vector(3 downto 0);
        ri : in integer;
        yu : out std_logic_vector(6 downto 0); ys, ynsu, yp : out std_logic; ynbu : out bit;
        yge, ylt : out boolean;
        ss, sd, sn, sab, ssi, us : out std_logic_vector(7 downto 0);
        sm : out std_logic_vector(11 downto 0));
end;
architecture r of dut is begin
  u   : entity work.rel_u   port map (a, b, yu);
  s   : entity work.rel_s   port map (a, b, ys);
  nsu : entity work.rel_nsu port map (a, b, ynsu);
  nbu : entity work.rel_nbu port map (ba, bb, ynbu);
  ar  : entity work.rel_a   port map (ri, b, yge, ylt);
  sa  : entity work.arith_s port map (a, b, ss, sd, sn, sab, ssi, sm);
  ua  : entity work.arith_u port map (a, b, us);
  p   : entity work.rel_p   port map (a, b, yp);
end;
