-- Translated from SystemVerilog by Surelog -sv2vhd: rtl/top.sv

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.sv2vhd_pkg.all;

entity top is
  port (
    clk : in std_logic;
    rst : in std_logic;
    en : in std_logic;
    d : in std_logic_vector(3 downto 0);
    q : out std_logic_vector(3 downto 0);
    z : out std_logic;
    m : out std_logic_vector(3 downto 0));
end entity top;

architecture sv of top is
begin
  process (all)
    variable v_m : std_logic_vector(3 downto 0);
  begin
    v_m := std_logic_vector(resize((resize(sv_u(d), maximum(m'length, maximum(d'length, q'length))) and (not resize(sv_u(q), maximum(m'length, maximum(d'length, q'length))))), m'length));
    if sv_is1(sv_truth(sv_u(en))) then
      v_m := std_logic_vector(resize((resize(sv_u(d), maximum(m'length, maximum(d'length, q'length))) xor resize(sv_u(q), maximum(m'length, maximum(d'length, q'length)))), m'length));
    end if;
    m <= v_m;
  end process;
  u : entity work.cnt
    generic map (
      W => 4)
    port map (
      clk => clk,
      rst => rst,
      en => en,
      d => d,
      q => q,
      z => z);
end architecture sv;
