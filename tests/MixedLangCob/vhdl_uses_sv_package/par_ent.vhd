-- MixedLangCob vhdl_uses_sv_package: a VHDL entity using a SystemVerilog
-- package: its parameter W sizes a port, and its function parity()
-- computes an output.
library ieee;
use ieee.std_logic_1164.all;
use work.sv_pkg.all;

entity par_ent is
  port (d : in  std_logic_vector(W - 1 downto 0);
        p : out std_logic;
        wd : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of par_ent is
begin
  p <= parity(d);
  wd <= std_logic_vector'(x"0" & "0110") when W = 6 else x"FF";
end architecture;
