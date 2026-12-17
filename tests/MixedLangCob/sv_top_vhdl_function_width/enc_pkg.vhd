-- MixedLangCob sv_top_vhdl_function_width: a VHDL package function sizes
-- the ports of a VHDL entity from its generic.
package enc_pkg is
  function log2ceil (n : positive) return natural;
end package;

package body enc_pkg is
  function log2ceil (n : positive) return natural is
    variable r : natural := 0;
  begin
    while 2 ** r < n loop
      r := r + 1;
    end loop;
    return r;
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.enc_pkg.all;

entity prio_enc is
  generic (N : positive := 8);
  port (req   : in  std_logic_vector(N-1 downto 0);
        idx   : out std_logic_vector(log2ceil(N)-1 downto 0);
        valid : out std_logic);
end entity;

architecture rtl of prio_enc is
begin
  process (req) is
  begin
    idx <= (others => '0');
    valid <= '0';
    for i in 0 to N - 1 loop
      if req(i) = '1' then
        idx <= std_logic_vector(to_unsigned(i, idx'length));
        valid <= '1';
      end if;
    end loop;
  end process;
end architecture;
