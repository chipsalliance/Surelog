-- MixedLangCob vhdl_top_sv_component_config: a VHDL top that instantiates
-- one component three times and binds the instances to two DIFFERENT SV
-- modules with CONFIGURATION SPECIFICATIONS (`for u_add : arith use entity
-- work.sv_add generic map (...) port map (...)`, `for others : arith use
-- entity work.sv_sub ...`): the binding indications rename the ports and
-- map the component's generic onto the SV parameters.  Each check_<n>
-- output is TRUE for every input value.
-- Oracle: golden.vhd, the same top with the SV modules written in VHDL,
-- run under nvc (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_top_sv_component_config is
  port (a, b : in  std_logic_vector(7 downto 0);
        s1   : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_component_config is
  component arith is
    generic (WIDTH : natural := 8);
    port (l, r : in  std_logic_vector(WIDTH-1 downto 0);
          o    : out std_logic_vector(WIDTH-1 downto 0));
  end component;

  for u_add : arith use entity work.sv_add
    generic map (W => WIDTH, K => 1)
    port map (x => l, y => r, s => o);
  for others : arith use entity work.sv_sub
    generic map (W => WIDTH)
    port map (x => l, y => r, d => o);

  signal s1_i, s2 : std_logic_vector(7 downto 0);
  signal s3 : std_logic_vector(3 downto 0);
  signal e1 : unsigned(7 downto 0);
begin
  u_add : arith port map (a, b, s1_i);
  u_sub : arith port map (l => a, r => b, o => s2);
  u_nib : arith generic map (WIDTH => 4)
    port map (l => a(3 downto 0), r => b(7 downto 4), o => s3);
  s1 <= s1_i;
  e1 <= unsigned(a) + unsigned(b) + 1;
  check_1 <= unsigned(s1_i) = e1;
  check_2 <= unsigned(s2) = unsigned(a) - unsigned(b);
  check_3 <= unsigned(s3) = unsigned(a(3 downto 0)) - unsigned(b(7 downto 4));
end architecture;
