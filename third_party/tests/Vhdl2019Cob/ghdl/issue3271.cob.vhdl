-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3271 (ent.vhdl and tb.vhdl, GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: a mode-view port (`view st_source_v of st_t`, its record
-- named explicitly) as the actual of a package procedure's `signal
-- inout` record formal, in a CONCURRENT procedure call that writes the
-- view's `out` element, reads its `in` element and leaves the `in`
-- element undriven ('Z', resolved with the top's driver of std_logic).
-- The top drives what the upstream tb drove from `in` ports, and each
-- upstream assertion is a check_<n> port that is TRUE for every input
-- value.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: the
-- 'Z' is connected as a constant and the procedure reads it back instead
-- of the resolved value (uhdm2rtlil #2211).
library ieee;
use ieee.std_logic_1164.all;

package pkg is
  type st_t is record
    valid : std_logic;
    ready : std_logic;
  end record;

  view st_source_v of st_t is
    valid : out;
    ready : in;
  end view;

  procedure st_pack(
    signal source : inout st_t;
    signal valid  : in std_logic;
    signal ready  : out std_logic
  );
end package;

package body pkg is
  procedure st_pack(
    signal source : inout st_t;
    signal valid  : in std_logic;
    signal ready  : out std_logic
  ) is
  begin
    source.valid <= valid;
    ready        <= source.ready;
    source.ready <= 'Z'; -- undriven
  end procedure;
end package body;

--

library ieee;
use ieee.std_logic_1164.all;

use work.pkg.all;

entity ent is
  port (
    source : view st_source_v of st_t;
    valid  : in std_logic;
    ready  : out std_logic
  );
begin end;

architecture behav of ent is
begin
  st_pack(source, valid, ready);
end architecture;

--

library ieee;
use ieee.std_logic_1164.all;

use work.pkg.all;

entity issue3271 is
  port (
    valid   : in  std_logic := '0';
    rdy_in  : in  std_logic := '0';
    ready   : out std_logic;
    valid_o : out std_logic;
    check_1, check_2 : out boolean
  );
begin end;

architecture behav of issue3271 is
  signal source  : st_t;
  signal ready_s : std_logic;
begin
  inst : entity work.ent
    port map (
      source => source,
      valid  => valid,
      ready  => ready_s
    );

  source.ready <= rdy_in;
  ready   <= ready_s;
  valid_o <= source.valid;

  check_1 <= source.valid = valid;
  check_2 <= ready_s = rdy_in;
end architecture;
