-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3426 (testsuite.sh, GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019 reserved words: PSL keywords that VHDL-2019 does NOT reserve
-- -- inherit, restrict_guarantee, assume_guarantee -- used as the names
-- of signals, ports, record elements, a mode view, a constant, a function
-- and a generate (the words it does reserve -- fairness, strong, vpkg,
-- private, view -- cannot be names).  The upstream generated one-signal
-- entities and checked
-- that the analyzer accepts or rejects each word; here the signals carry
-- logic from `in` ports, and each check_<n> port is TRUE for every input.
entity w_inherit is
  port (inherit : in bit; restrict_guarantee : out bit);
end entity;

architecture a of w_inherit is
  signal assume_guarantee : bit;
begin
  assume_guarantee <= not inherit;
  restrict_guarantee <= assume_guarantee;
end architecture;

package w_pkg is
  type rec is record
    inherit, assume_guarantee : bit;
  end record;
  view restrict_guarantee of rec is
    inherit : in;
    assume_guarantee : out;
  end view;
  function inherit (x : bit_vector) return bit;
  constant assume_guarantee : natural := 3;
end package;

package body w_pkg is
  function inherit (x : bit_vector) return bit is
    variable r : bit := '0';
  begin
    for i in x'range loop
      r := r xor x(i);
    end loop;
    return r;
  end function;
end package body;

use work.w_pkg.all;

entity w_view is
  port (p : view restrict_guarantee);
end entity;

architecture a of w_view is
begin
  p.assume_guarantee <= p.inherit;
end architecture;

use work.w_pkg.all;

entity issue3426 is
  port (inherit : in bit_vector(3 downto 0) := "0000";
        restrict_guarantee : out bit;
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture a of issue3426 is
  signal rg, ag : bit;
  signal r : rec;
begin
  u : entity work.w_inherit port map (inherit => inherit(0), restrict_guarantee => rg);
  assume_guarantee : for i in 0 to 0 generate
    ag <= work.w_pkg.inherit(inherit);
  end generate;
  r.inherit <= inherit(1);
  uv : entity work.w_view port map (p => r);
  restrict_guarantee <= rg;
  check_1 <= rg = not inherit(0);
  check_2 <= ag = (inherit(0) xor inherit(1) xor inherit(2) xor inherit(3));
  check_3 <= r.assume_guarantee = inherit(1);
  check_4 <= work.w_pkg.assume_guarantee = 3;
end architecture;
