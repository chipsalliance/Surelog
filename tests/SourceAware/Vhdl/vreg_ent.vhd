-- vreg_ent.vhd: the entity alone, its architectures live elsewhere
library IEEE;
use IEEE.STD_LOGIC_1164.ALL;
use work.Cfg_Pkg.all;

entity VReg is
  generic (W : natural := DEF_W;   -- defaulted from a package constant
           LO : integer := 0);
  port (Clk : in  std_logic;
        D   : in  std_logic_vector(W - 1 downto 0);
        Up  : in  std_logic_vector(LO to LO + W - 1) := (others => '0');   -- ascending, nonzero-based capable
        Q   : out std_logic_vector(W - 1 downto 0));
end entity VReg;
