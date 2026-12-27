-- TranslateVhd2Sv: two units in one file (multi-unit files stay
-- multi-unit), generics, a clocked process with an asynchronous reset, a
-- combinational process, a ranged integer, selected and conditional
-- assignments, aggregates and an instance with a generic map.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.types_pkg.all;

entity sel is
  port (m : in  mode_t;
        a : in  std_logic_vector(7 downto 0);
        b : in  std_logic_vector(7 downto 0);
        y : out std_logic_vector(7 downto 0));
end entity;

architecture rtl of sel is
begin
  process (m, a, b)
  begin
    case m is
      when M_PASS => y <= a;
      when M_ADD  => y <= std_logic_vector(unsigned(a) + unsigned(b));
      when M_XOR  => y <= a xor b;
      when others => y <= (others => '0');
    end case;
  end process;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.types_pkg.all;

entity core is
  generic (W : positive := 8);
  port (clk   : in  std_logic;
        rst   : in  std_logic;
        en    : in  std_logic;
        op    : in  std_logic_vector(1 downto 0);
        a     : in  std_logic_vector(W - 1 downto 0);
        b     : in  std_logic_vector(W - 1 downto 0);
        q     : out std_logic_vector(W - 1 downto 0);
        cnt   : out integer range 0 to 15;
        flags : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of core is
  signal m     : mode_t;
  signal r     : std_logic_vector(W - 1 downto 0);
  signal p     : pair_t;
  signal inc   : std_logic_vector(3 downto 0);
  signal n     : integer range 0 to 15;
begin
  with op select m <=
    M_PASS when "00",
    M_ADD  when "01",
    M_XOR  when "10",
    M_HOLD when others;

  u_sel : entity work.sel port map (m => m, a => a, b => b, y => r);

  p.lo <= r(3 downto 0);
  p.hi <= r(7 downto 4);

  u_leaf : entity work.leaf
    generic map (W => 4, K => 3)
    port map (a => p.lo, y => inc);

  process (clk, rst)
  begin
    if rst = '1' then
      q <= (others => '0');
      n <= 0;
    elsif rising_edge(clk) then
      if en = '1' then
        q <= r;
        if n = 15 then
          n <= 0;
        else
          n <= n + 1;
        end if;
      end if;
    end if;
  end process;

  cnt <= n;
  flags <= (3 => '1', 0 => p.hi(0), others => '0') when inc = "0000" else
           inc xor p.hi;
end architecture;
