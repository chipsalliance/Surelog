-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlSynth/synth/view02 (view03_pkg.vhdl and view03.vhdl, GHDL
-- testsuite, GPL-2.0-or-later).
-- VHDL-2019: a mode view whose elements are themselves mode views of a
-- record (tx : view channel_master_view; rx : view channel_slave_view,
-- the 'converse alias), used as the port of a CLOCKED handshake that
-- reads and writes the nested elements (b.rx.ready, b.tx.data).  The
-- upstream tb drove the bidirectional channel; here a new top drives the
-- view's `in` elements from `in` ports, and check_<n> compares the
-- entity, cycle by cycle, with a reference model written without views:
-- TRUE in every cycle (both start uninitialized).
library ieee;
use ieee.std_logic_1164.all;

package view03_pkg is
  type channel_t is record
    data : std_logic_vector(7 downto 0);
    valid : std_logic;
    ready : std_logic;
  end record;

  view channel_master_view of channel_t is
    valid : out;
    data : out;
    ready : in;
  end view channel_master_view;

  alias channel_slave_view is channel_master_view'converse;

  type bidir_t is record
    tx : channel_t;
    rx : channel_t;
  end record;

  view bidir_master_view of bidir_t is
    tx : view channel_master_view;
    rx : view channel_slave_view;
  end view;

  alias bidir_slave_view is bidir_master_view'converse;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.view03_pkg.all;

entity view03 is
  port (
    clk : std_logic;
    rst : std_logic;
    b : view bidir_master_view);
end;

architecture rtl of view03 is
begin
  process (clk)
  begin
    if rising_edge(clk) then
      if rst = '1' then
        b.tx.valid <= '0';
        b.rx.ready <= '1';
      else
        if b.rx.ready = '1' and b.rx.valid = '1' then
          b.rx.ready <= '0';
          b.tx.data <= not b.rx.data;
          b.tx.valid <= '1';
        end if;
        if b.tx.valid = '1' and b.tx.ready = '1' then
          b.tx.valid <= '0';
          b.rx.ready <= '1';
        end if;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use work.view03_pkg.all;

entity view03_top is
  port (
    clk      : in  std_logic := '0';
    rst      : in  std_logic := '1';
    rx_valid : in  std_logic := '0';
    rx_data  : in  std_logic_vector(7 downto 0) := x"00";
    tx_ready : in  std_logic := '0';
    tx_valid : out std_logic;
    tx_data  : out std_logic_vector(7 downto 0);
    check_1, check_2 : out boolean);
end;

architecture rtl of view03_top is
  signal b : bidir_t;
  -- the reference model: the same handshake, without views
  signal r_tx_valid, r_rx_ready : std_logic;
  signal r_tx_data : std_logic_vector(7 downto 0);
begin
  b.rx.valid <= rx_valid;
  b.rx.data  <= rx_data;
  b.tx.ready <= tx_ready;

  u : entity work.view03 port map (clk => clk, rst => rst, b => b);

  ref : process (clk)
  begin
    if rising_edge(clk) then
      if rst = '1' then
        r_tx_valid <= '0';
        r_rx_ready <= '1';
      else
        if r_rx_ready = '1' and rx_valid = '1' then
          r_rx_ready <= '0';
          r_tx_data <= not rx_data;
          r_tx_valid <= '1';
        end if;
        if r_tx_valid = '1' and tx_ready = '1' then
          r_tx_valid <= '0';
          r_rx_ready <= '1';
        end if;
      end if;
    end if;
  end process ref;

  tx_valid <= b.tx.valid;
  tx_data  <= b.tx.data;

  check_1 <= b.tx.valid = r_tx_valid and b.rx.ready = r_rx_ready;
  check_2 <= b.tx.data = r_tx_data;
end architecture rtl;
