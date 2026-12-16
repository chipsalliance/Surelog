-- vtop.vhd: two units in one file, all association forms
library ieee;
use ieee.std_logic_1164.all;

entity VHelper is
  port (A : in std_logic; Y : out std_logic);
end entity;
architecture Rtl of VHelper is begin Y <= not A; end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity VTop is
  port (Clk : in std_logic;
        Data, Backup : in std_logic_vector(7 downto 0);
        Q8, Q8b : out std_logic_vector(7 downto 0);
        Q4 : out std_logic_vector(3 downto 0);
        Y  : out std_logic);
end entity VTop;

architecture Struct of VTop is
  component VReg is
    generic (W : natural := 4; LO : integer := 0);
    port (Clk : in std_logic; D : in std_logic_vector(W - 1 downto 0);
          Up : in std_logic_vector(LO to LO + W - 1) := (others => '0');
          Q : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  -- named, entity instantiation, explicit architecture
  U_Fast : entity work.VReg(Rtl_A)
    generic map (W => 8)
    port map (Clk => Clk, D => Data, Up => Backup, Q => Q8);
  -- positional, component instantiation (default binding: last arch)
  U_Slow : VReg generic map (8, 0) port map (Clk, Backup, Data, Q8b);
  -- defaulted generic, open actual
  U_Def : entity work.VReg
    port map (Clk => Clk, D => Data(3 downto 0), Up => open, Q => Q4);
`if TOOL_TYPE = "SYNTHESIS" then
  U_H : entity work.VHelper port map (A => Clk, Y => Y);
`else
  Y <= '0';  -- inactive conditional-analysis arm
`end if
end architecture Struct;
