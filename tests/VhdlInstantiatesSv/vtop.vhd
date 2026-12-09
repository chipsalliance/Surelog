library ieee;
use ieee.std_logic_1164.all;

-- VHDL instantiating SystemVerilog: by component (named and positional
-- generics), in a for-generate, and by direct entity instantiation.
entity vtop is
  generic (N : natural := 3);
  port (clk : in std_logic;
        a   : in std_logic;
        d   : in std_logic_vector(2*N - 1 downto 0);
        q   : out std_logic_vector(2*N - 1 downto 0);
        p   : out std_logic_vector(2*N - 1 downto 0);
        y   : out std_logic_vector(1 downto 0));
end entity;

architecture rtl of vtop is
  component sv_reg is
    generic (W : integer);
    port (clk : in std_logic;
          d   : in std_logic_vector(W - 1 downto 0);
          q   : out std_logic_vector(W - 1 downto 0));
  end component;
  component SV_PIPE is
    generic (W : integer; DEPTH : integer);
    port (clk : in std_logic;
          d   : in std_logic_vector(W - 1 downto 0);
          q   : out std_logic_vector(W - 1 downto 0));
  end component;
begin
  u_reg : sv_reg generic map (W => 2*N) port map (clk => clk, d => d, q => q);
  u_pipe : SV_PIPE generic map (2*N, 3) port map (clk, d, p);
  g : for i in 0 to 1 generate
    u_inv : entity work.sv_inv port map (a, y(i));
  end generate;
end architecture;
