-- MixedLangCob vhdl_top_sv_clog2_param: a VHDL top setting an SV
-- parameter N from a VHDL generic map in a for generate (N = 4, 8, 16):
-- the SV output width is $clog2(N), and the VHDL side sizes the actual
-- with its own ceil-log2 function of the same generic.  check_1 is TRUE
-- for every input.
-- Oracle: golden.vhd, sv_enc.sv written in VHDL, run under nvc
-- (--std=2019) with every check TRUE.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity vhdl_top_sv_clog2_param is
  port (k : in natural range 0 to 15 := 0;
        en : in std_logic := '0';
        idx16 : out std_logic_vector(3 downto 0);
        check_1 : out boolean);
end entity;
architecture rtl of vhdl_top_sv_clog2_param is
  function clog2(n : positive) return natural is
    variable r : natural := 0;
  begin
    while 2 ** r < n loop
      r := r + 1;
    end loop;
    return r;
  end function;
  component sv_enc is
    generic (N : integer := 8);
    port (onehot : in std_logic_vector(N - 1 downto 0);
          idx : out std_logic_vector(clog2(N) - 1 downto 0);
          any : out std_logic);
  end component;
  type ok_t is array (0 to 2) of boolean;
  signal ok : ok_t;
begin
  g : for j in 0 to 2 generate
    constant N : positive := 4 * 2 ** j;
    signal oh : std_logic_vector(N - 1 downto 0);
    signal ix : std_logic_vector(clog2(N) - 1 downto 0);
    signal an : std_logic;
  begin
    process (k, en) is
    begin
      oh <= (others => '0');
      if en = '1' then
        oh(k mod N) <= '1';
      end if;
    end process;
    u : sv_enc generic map (N => N) port map (onehot => oh, idx => ix, any => an);
    ok(j) <= (an = en) and (to_integer(unsigned(ix)) = (k mod N) or en = '0')
             and (unsigned(ix) = 0 or en = '1');
    last : if j = 2 generate
      idx16 <= ix;
    end generate;
  end generate;
  check_1 <= ok(0) and ok(1) and ok(2);
end architecture;
