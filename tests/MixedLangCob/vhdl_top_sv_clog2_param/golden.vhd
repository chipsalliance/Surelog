-- Oracle of vhdl_top_sv_clog2_param: sv_enc.sv written in VHDL (as the
-- entity sv_enc), with top.vhd's architecture, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
package clog2_pkg is
  function clog2(n : positive) return natural;
end package;
package body clog2_pkg is
  function clog2(n : positive) return natural is
    variable r : natural := 0;
  begin
    while 2 ** r < n loop
      r := r + 1;
    end loop;
    return r;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.clog2_pkg.all;
entity sv_enc is
  generic (N : integer := 8);
  port (onehot : in std_logic_vector(N - 1 downto 0);
        idx : out std_logic_vector(clog2(N) - 1 downto 0);
        any : out std_logic);
end entity;
architecture rtl of sv_enc is
begin
  process (onehot) is
    variable r : std_logic_vector(clog2(N) - 1 downto 0);
  begin
    r := (others => '0');
    for i in 0 to N - 1 loop
      if onehot(i) = '1' then
        r := std_logic_vector(to_unsigned(i, clog2(N)));
      end if;
    end loop;
    idx <= r;
  end process;
  any <= or onehot;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.clog2_pkg.all;
entity vhdl_top_sv_clog2_param_golden is
  port (k : in natural range 0 to 15 := 0;
        en : in std_logic := '0';
        idx16 : out std_logic_vector(3 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_clog2_param_golden is
  type ok_t is array (0 to 2) of boolean;
  signal ok : ok_t;
begin
  g : for j in 0 to 2 generate
    constant N : positive := 4 * 2 ** j;
    signal oh : std_logic_vector(N - 1 downto 0);
    signal ix : std_logic_vector(clog2(N) - 1 downto 0);
    signal an : std_logic;
  begin
    process (k, en) is
    begin
      oh <= (others => '0');
      if en = '1' then
        oh(k mod N) <= '1';
      end if;
    end process;
    u : entity work.sv_enc generic map (N => N) port map (onehot => oh, idx => ix, any => an);
    ok(j) <= (an = en) and (to_integer(unsigned(ix)) = (k mod N) or en = '0')
             and (unsigned(ix) = 0 or en = '1');
    last : if j = 2 generate
      idx16 <= ix;
    end generate;
  end generate;
  check_1 <= ok(0) and ok(1) and ok(2);
end architecture;
