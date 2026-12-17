-- MixedLangCob vhdl_gen_sv_instances: a VHDL for-generate whose body holds
-- an if-generate choosing between two SystemVerilog modules by the index's
-- parity (direct entity instantiation of sv_add, component instantiation
-- of sv_rot), each parameter set from the index.  Each check_<n> port is
-- TRUE for every input value.
-- Oracle: golden.vhd, the SystemVerilog modules written in VHDL under the
-- same top, run under nvc (--std=2019) with every check TRUE and proven
-- by yosys on GHDL's synthesis of it.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity vhdl_gen_sv_instances is
  port (x : in std_logic_vector(7 downto 0) := x"00";
        y0, y1, y2, y3 : out std_logic_vector(7 downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_gen_sv_instances is
  component sv_rot is
    generic (K : integer := 0);
    port (x : in std_logic_vector(7 downto 0);
          y : out std_logic_vector(7 downto 0));
  end component;
  type vec_t is array (0 to 3) of std_logic_vector(7 downto 0);
  signal y : vec_t;
  signal e0, e2 : std_logic_vector(7 downto 0);
begin
  g : for i in 0 to 3 generate
    ev : if i mod 2 = 0 generate
      u : entity work.sv_add generic map (K => i + 1) port map (x => x, y => y(i));
    else od : generate
      u : sv_rot generic map (K => i) port map (x => x, y => y(i));
    end generate;
  end generate;
  y0 <= y(0); y1 <= y(1); y2 <= y(2); y3 <= y(3);
  e0 <= std_logic_vector(unsigned(x) + 1);
  e2 <= std_logic_vector(unsigned(x) + 3);
  check_1 <= y(0) = e0 and y(2) = e2;
  check_2 <= y(1) = (x(6 downto 0) & x(7)) and y(3) = (x(4 downto 0) & x(7 downto 5));
end architecture;
