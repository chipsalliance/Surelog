-- A generic counter with an FSM: process with a sensitivity list,
-- if/elsif, case, conditional and selected concurrent assignments.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.cfg_pkg.all;

entity counter is
  generic (WIDTH : natural := 8);
  port (clk, rst : in  std_logic;
        en       : in  std_logic;
        q        : out std_logic_vector(WIDTH - 1 downto 0);
        busy     : out std_logic;
        par      : out std_logic);
end entity;

architecture rtl of counter is
  signal cnt : unsigned(WIDTH - 1 downto 0);
  signal st  : state_t;
begin
  seq : process(clk, rst)
  begin
    if rst = '1' then
      cnt <= (others => '0');
      st  <= IDLE;
    elsif rising_edge(clk) then
      if en = '1' then
        cnt <= cnt + 1;
      end if;
      case st is
        when IDLE   => st <= RUN;
        when RUN    => if cnt = 3 then st <= DONE; end if;
        when others => null;
      end case;
    end if;
  end process;

  q <= std_logic_vector(cnt) when st /= DONE else (others => '1');
  with st select
    busy <= '1' when RUN,
            '0' when others;
  par <= parity(std_logic_vector(cnt));
end architecture;
