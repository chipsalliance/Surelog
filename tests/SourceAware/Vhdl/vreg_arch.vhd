-- vreg_arch.vhd: two architectures of VReg in one file
library ieee;
use ieee.std_logic_1164.all;
use work.cfg_pkg.all;

architecture Rtl_A of VReg is   -- first analyzed: not selected
begin
  process (Clk) begin
    if rising_edge(Clk) then Q <= D; end if;
  end process;
end architecture Rtl_A;

architecture Rtl_B of VReg is   -- last analyzed: the default binding
  signal \Odd Name\ : std_logic_vector(W - 1 downto 0);
begin
  \Odd Name\ <= Inv(D);
  process (Clk) begin
    if rising_edge(Clk) then
      Q <= \Odd Name\ after 1 ns;   -- timing kept?
    end if;
  end process;
end architecture Rtl_B;
