-- Oracle of sv_top_vhdl_clocked: top.sv written in VHDL, run under nvc.
-- nvc: acc.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_clocked_golden is
  port (clk, rst, en : in std_logic := '0';
        d : in std_logic_vector(7 downto 0) := x"00";
        q : out std_logic_vector(7 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_clocked_golden is
  signal q8 : std_logic_vector(7 downto 0);
  signal c8, c4 : std_logic_vector(3 downto 0);
  signal q12 : std_logic_vector(11 downto 0);
  signal rq8 : unsigned(7 downto 0) := (others => '0');
  signal rc8 : unsigned(3 downto 0) := (others => '0');
  signal rq12 : unsigned(11 downto 0) := (others => '0');
  signal nen : std_logic;
  signal d12 : std_logic_vector(11 downto 0);
begin
  nen <= not en;
  d12 <= x"0" & d;
  u8 : entity work.acc generic map (W => 8) port map (clk, rst, en, d, q8, c8);
  u12 : entity work.acc generic map (W => 12) port map (clk, rst, nen, d12, q12, c4);
  process (clk) is
  begin
    if rising_edge(clk) then
      if rst = '1' then
        rq8 <= (others => '0'); rc8 <= (others => '0'); rq12 <= (others => '0');
      elsif en = '1' then
        rq8 <= rq8 + unsigned(d); rc8 <= rc8 + 1;
      else
        rq12 <= rq12 + unsigned(d12);
      end if;
    end if;
  end process;
  q <= q8;
  check_1 <= unsigned(q8) = rq8;
  check_2 <= unsigned(c8) = rc8;
  check_3 <= unsigned(q12) = rq12;
end architecture;
