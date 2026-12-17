-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3415 (repro1.vhdl and repro2.vhdl, GHDL testsuite,
-- GPL-2.0-or-later).
-- VHDL-2019: an element of a mode-view port (p.Valid) and a SLICE of an
-- element (p.Addr (7 downto 0)) as the actuals of a sub-entity's ports,
-- beside the same port map on a plain record port (repro2).  The
-- upstream left the sub-entity empty; here it computes an output from
-- its ports, the record's Addr element is constrained (16 bits;
-- unconstrained upstream) so that this case does not repeat
-- issue3173's, and a new top drives both records from `in` ports.  Each
-- check_<n> port is TRUE for every input value.
package repro1_pkg is
    type Inter is record
        Valid : bit;
        Addr  : bit_vector(15 downto 0);
    end record;

    view InterSlave of Inter is
      Valid : in;
      Addr : in;
    end view;
end;

entity repro1_sub is
  port (
    v : bit;
    ad : bit_vector(7 downto 0);
    q : out bit_vector(7 downto 0));
end;

architecture behav of repro1_sub is
begin
  q <= ad when v = '1' else x"00";
end;

use work.repro1_pkg.all;

entity repro1_top is
  port (
    p : view InterSlave;
    q : out bit_vector(7 downto 0));
end;

architecture behav of repro1_top is
begin
  inst: entity work.repro1_sub
    port map (
      v => p.Valid,
      ad => p.Addr (7 downto 0),
      q => q);
end;

use work.repro1_pkg.all;

entity repro2_top is
  port (
    p : Inter;
    q : out bit_vector(7 downto 0));
end;

architecture behav of repro2_top is
begin
  inst: entity work.repro1_sub
    port map (
      v => p.Valid,
      ad => p.Addr (15 downto 8),
      q => q);
end;

use work.repro1_pkg.all;

entity issue3415 is
  port (
    valid : in bit := '0';
    addr  : in bit_vector(15 downto 0) := x"0000";
    q1, q2 : out bit_vector(7 downto 0);
    check_1, check_2 : out boolean);
end;

architecture behav of issue3415 is
  signal a : Inter;
  signal q1_s, q2_s : bit_vector(7 downto 0);
begin
  a.Valid <= valid;
  a.Addr  <= addr;
  u1 : entity work.repro1_top port map (p => a, q => q1_s);
  u2 : entity work.repro2_top port map (p => a, q => q2_s);
  q1 <= q1_s;
  q2 <= q2_s;
  check_1 <= q1_s = addr(7 downto 0) when valid = '1' else q1_s = x"00";
  check_2 <= q2_s = addr(15 downto 8) when valid = '1' else q2_s = x"00";
end;
