-- MixedLangCob sv_top_vhdl_cond_actuals: a VHDL entity whose generic MODE,
-- set from SV, selects through VHDL-2019 CONDITIONAL EXPRESSIONS
-- (LCS-2016-006): the actuals of a sub-entity's port map (`x => a when
-- MODE = 0 else b`, `v => p when sel = '1' else not p`) and the initial
-- value of a constant (`K : ... := "0101" when MODE = 0 else "1010"`).
library ieee;
use ieee.std_logic_1164.all;

entity cond_leaf is
  port (x : in std_logic_vector(7 downto 0);
        v : in std_logic_vector(3 downto 0);
        y : out std_logic_vector(7 downto 0);
        w : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of cond_leaf is
begin
  y <= x(6 downto 0) & x(7);
  w <= not v;
end architecture;

library ieee;
use ieee.std_logic_1164.all;

entity cond_wrap is
  generic (MODE : natural := 0);
  port (a, b : in std_logic_vector(7 downto 0);
        p : in std_logic_vector(3 downto 0);
        sel : in std_logic;
        y : out std_logic_vector(7 downto 0);
        w : out std_logic_vector(3 downto 0);
        k : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of cond_wrap is
  constant K_C : std_logic_vector(3 downto 0) := "0101" when MODE = 0 else
                                                 "1010";
begin
  u : entity work.cond_leaf
    port map (x => a when MODE = 0 else b,
              v => p when sel = '1' else not p,
              y => y, w => w);
  k <= K_C;
end architecture;
