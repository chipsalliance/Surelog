-- Oracle of vhdl_uses_sv_package: sv_pkg.sv and top.sv written in VHDL,
-- with par_ent.vhd's entity under them, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;

package sv_pkg is
  constant W : integer := 6;
  function parity (d : std_logic_vector) return std_logic;
end package;

package body sv_pkg is
  function parity (d : std_logic_vector) return std_logic is
  begin
    return xor d;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.sv_pkg.all;

entity par_ent is
  port (d : in  std_logic_vector(W - 1 downto 0);
        p : out std_logic;
        wd : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of par_ent is
begin
  p <= parity(d);
  wd <= std_logic_vector'(x"0" & "0110") when W = 6 else x"FF";
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.sv_pkg.all;

entity vhdl_uses_sv_package_golden is
  port (d : in std_logic_vector(W - 1 downto 0) := (others => '0');
        q : out std_logic_vector(W downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_uses_sv_package_golden is
  signal p : std_logic;
  signal wd : std_logic_vector(7 downto 0);
begin
  u : entity work.par_ent port map (d => d, p => p, wd => wd);
  q <= d & p;
  check_1 <= p = (xor d);
  check_2 <= wd = x"06" and q'length = 7;
end architecture;
