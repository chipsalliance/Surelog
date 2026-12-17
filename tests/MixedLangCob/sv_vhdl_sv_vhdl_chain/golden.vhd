-- Oracle of sv_vhdl_sv_vhdl_chain: mid_sv.sv and top.sv written in VHDL
-- around leaf.vhd and mid_vhd.vhd, run under nvc.
-- nvc: leaf.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;

entity mid_sv is
  generic (K : integer := 1);
  port (a : in std_logic_vector(7 downto 0); b : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of mid_sv is
  signal t : std_logic_vector(7 downto 0);
begin
  u_leaf : entity work.leaf generic map (K => K) port map (x => a xor x"0f", y => t);
  b <= t;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity mid_vhd is
  generic (K : natural := 1);
  port (p : in  std_logic_vector(7 downto 0);
        q : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of mid_vhd is
  component mid_sv is
    generic (K : integer := 1);
    port (a : in std_logic_vector(7 downto 0); b : out std_logic_vector(7 downto 0));
  end component;
  signal m : std_logic_vector(7 downto 0);
begin
  u1 : mid_sv generic map (K => K) port map (a => p, b => m);
  u2 : mid_sv generic map (K => 2 * K) port map (a => m, b => q);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_vhdl_sv_vhdl_chain_golden is
  port (d : in std_logic_vector(7 downto 0) := x"00";
        r : out std_logic_vector(7 downto 0);
        check_1 : out boolean);
end entity;

architecture rtl of sv_vhdl_sv_vhdl_chain_golden is
  signal r_s, s1, e : std_logic_vector(7 downto 0);
begin
  u : entity work.mid_vhd generic map (K => 3) port map (p => d, q => r_s);
  r <= r_s;
  s1 <= std_logic_vector(unsigned(d xor x"0f") + 3);
  e <= std_logic_vector(unsigned(s1 xor x"0f") + 6);
  check_1 <= r_s = e;
end architecture;
