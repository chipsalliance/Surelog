-- MixedLangCob sv_top_vhdl_cond_analysis: a VHDL-2019 entity whose
-- interface and architecture are chosen by CONDITIONAL ANALYSIS (LRM 24.2)
-- on the standard identifiers: the port list on VHDL_VERSION, the
-- generic's default and the implementation on TOOL_TYPE.  A simulator and
-- a synthesis tool analyze different branches that declare the same
-- ports and compute the same function.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity parity_mix is
  `if VHDL_VERSION >= "2019" then
  generic (
    `if TOOL_TYPE = "SYNTHESIS" then
    SEED : natural := 5;
    `else
    SEED : natural := 5;
    `end if
    W : positive := 8;
  );
  port (
    d : in std_logic_vector(W - 1 downto 0);
    p : out std_logic;
    h : out std_logic_vector(W - 1 downto 0);
  );
  `else
  generic (SEED : natural := 0; W : positive := 1);
  port (d : in std_logic_vector(W - 1 downto 0); p : out std_logic);
  `end if
end entity;

architecture rtl of parity_mix is
begin
  `if TOOL_TYPE = "SYNTHESIS" then
  p <= xor d;
  `else
  process (d) is
    variable acc : std_logic;
  begin
    acc := '0';
    for i in d'range loop
      acc := acc xor d(i);
    end loop;
    p <= acc;
  end process;
  `end if
  h <= std_logic_vector(rotate_left(unsigned(d), SEED mod W)) xor
       std_logic_vector(to_unsigned(SEED, W));
end architecture;
