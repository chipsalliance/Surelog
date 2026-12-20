-- MixedLangCob sv_top_vhdl_view_buffer: a VHDL package's record and a
-- VHDL-2019 MODE VIEW whose element modes include BUFFER (`cnt, flag :
-- buffer` beside `d : in` and `sum : out`); the entity reads its own
-- buffer elements back to compute sum.
library ieee;
use ieee.std_logic_1164.all;

package acc_pkg is
  type acc_t is record
    d    : std_logic_vector(3 downto 0);
    cnt  : std_logic_vector(4 downto 0);
    flag : std_logic;
    sum  : std_logic_vector(5 downto 0);
  end record;

  view acc_v of acc_t is
    d         : in;
    cnt, flag : buffer;
    sum       : out;
  end view;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.acc_pkg.all;

entity acc_core is
  port (p : view acc_v);
end entity;

architecture rtl of acc_core is
begin
  p.cnt  <= p.d & '0';
  p.flag <= p.d(3);
  -- the buffer elements are read back
  p.sum  <= std_logic_vector(unsigned('0' & p.cnt) + 1) when p.flag = '1'
            else '0' & p.cnt;
end architecture;
