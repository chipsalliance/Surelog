-- Oracle of sv_vhdl_sv_gen_nested: top.sv and mid_sv.sv written in VHDL,
-- run under nvc.
-- nvc: leaf.vhd golden.vhd mid_vhd.vhd
library ieee;
use ieee.std_logic_1164.all;

entity mid_sv is
  generic (IDX : integer := 0);
  port (a : in std_logic_vector(7 downto 0); y : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of mid_sv is
begin
  u_leaf : entity work.leaf generic map (K => 2 * IDX + 1) port map (a => a, y => y);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_vhdl_sv_gen_nested_golden is
  port (a0, a1, a2 : in std_logic_vector(7 downto 0) := x"00";
        e1 : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_vhdl_sv_gen_nested_golden is
  component mid_vhd is
    generic (N : natural := 2; EXTRA : boolean := false);
    port (a : in  std_logic_vector(8 * N - 1 downto 0);
          y : out std_logic_vector(8 * N - 1 downto 0);
          e : out std_logic_vector(7 downto 0));
  end component;
  signal y0 : std_logic_vector(15 downto 0);
  signal y1 : std_logic_vector(23 downto 0);
  signal e0, e1_s : std_logic_vector(7 downto 0);
  function plus(a : std_logic_vector(7 downto 0); k : natural) return std_logic_vector is
  begin
    return std_logic_vector(unsigned(a) + k);
  end function;
begin
  blk : for g in 0 to 1 generate
    two : if g = 0 generate
      u : mid_vhd generic map (N => 2, EXTRA => false)
        port map (a => a1 & a0, y => y0, e => e0);
    else three : generate
      u : mid_vhd generic map (N => 3, EXTRA => true)
        port map (a => a2 & a1 & a0, y => y1, e => e1_s);
    end generate;
  end generate;
  e1 <= e1_s;
  check_1 <= y0(7 downto 0) = plus(a0, 1) and y0(15 downto 8) = plus(a1, 3) and e0 = x"00";
  check_2 <= y1(7 downto 0) = plus(a0, 1) and y1(15 downto 8) = plus(a1, 3) and
             y1(23 downto 16) = plus(a2, 5);
  check_3 <= e1_s = plus(a0, 7);
end architecture;
