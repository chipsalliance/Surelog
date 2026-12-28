-- Translated from SystemVerilog by Surelog -sv2vhd: ip/cnt.sv

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.sv2vhd_pkg.all;

entity cnt is
  generic (
    W : integer := 8);
  port (
    clk : in std_logic;
    rst : in std_logic;
    en : in std_logic;
    d : in std_logic_vector((W - 1) downto 0);
    q : out std_logic_vector((W - 1) downto 0);
    z : out std_logic);
end entity cnt;

architecture sv of cnt is
  signal r : std_logic_vector((W - 1) downto 0);
begin
  q <= std_logic_vector(resize(resize(sv_u(r), maximum(q'length, r'length)), q'length));
  z <= sv_bit(sv_sel(sv_eq(resize(sv_u(r), maximum(r'length, 32)), sv_intu(0, maximum(r'length, 32))), unsigned'("1"), unsigned'("0")));
  process (clk)
  begin
    if rising_edge(clk) then
      if sv_is1(sv_truth(sv_u(rst))) then
        r <= std_logic_vector(resize(to_unsigned(0, maximum(r'length, 1)), r'length));
      else
        if sv_is1(sv_truth(sv_u(en))) then
          r <= std_logic_vector(resize((resize(sv_u(r), maximum(r'length, maximum(r'length, 1))) + resize(unsigned'("1"), maximum(r'length, maximum(r'length, 1)))), r'length));
        else
          r <= std_logic_vector(resize(resize(sv_u(d), maximum(r'length, d'length)), r'length));
        end if;
      end if;
    end if;
  end process;
end architecture sv;
