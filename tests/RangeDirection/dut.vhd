-- The written direction of a range (vhpiIsUpP): left and right alone
-- cannot order a null range or bounds that are not static.
library ieee;
use ieee.std_logic_1164.all;

entity range_dir is
  generic (W : natural := 8);
  port (
    d_down : in  std_logic_vector(W - 1 downto 0);
    d_up   : in  std_logic_vector(0 to W - 1);
    q_down : out std_logic_vector(W - 1 downto 0);
    q_up   : out std_logic_vector(0 to W - 1)
  );
end entity;

architecture rtl of range_dir is
  subtype word_t is std_logic_vector(7 downto 0);
  signal null_down : std_logic_vector(0 downto 7);  -- null, descending
  signal null_up   : std_logic_vector(7 to 0);      -- null, ascending
  signal wd        : word_t;                        -- the subtype's range
  signal r         : std_logic_vector(d_up'range);  -- a copied range
begin
  wd     <= d_down;
  r      <= d_up;
  q_down <= wd;
  q_up   <= r;
end architecture;
