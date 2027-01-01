-- ieee.std_logic_arith compares an UNSIGNED or a SIGNED with an INTEGER
-- after CONV_SIGNED(R, L'length + 1), resp. CONV_SIGNED(R, L'length): the
-- integer is truncated (nvc: unsigned("0100") >= 16 is TRUE, 16 reading
-- "10000" = -16).
library ieee;
use ieee.std_logic_1164.all;
use ieee.std_logic_arith.all;
entity dut is
  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);
        ge_u4i, lt_u4i, eq_iu4, gt_s4i, le_is4, ge_u4k, eq_s4k,
        lt_u4small : out boolean);
end entity;
architecture rtl of dut is
begin
  ge_u4i <= unsigned(l4) >= ri;         -- ri truncated to 5 bits
  lt_u4i <= unsigned(l4) < ri;
  eq_iu4 <= ri = unsigned(l4);          -- (INTEGER, UNSIGNED)
  gt_s4i <= signed(l4) > ri;            -- ri truncated to 4 bits
  le_is4 <= ri <= signed(l4);           -- (INTEGER, SIGNED)
  ge_u4k <= unsigned(l4) >= 16;         -- 16 reads "10000" = -16: TRUE
  eq_s4k <= signed(l4) = 20;            -- 20 reads "0100" = 4
  lt_u4small <= unsigned(l4) < 9;       -- 9 fits in 5 bits: unchanged
end architecture;
