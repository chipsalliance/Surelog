-- An attribute specification names objects declared before it (LRM
-- 7.2).  nvc 1.23.1 rejects the marked lines ("no visible declaration");
-- the rest is legal.
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (clk : in std_logic;
        d : in std_logic;
        q : out std_logic);
  attribute keep : boolean;
  attribute keep of d : signal is true;
end entity;

architecture rtl of dut is
  attribute note : string;
  attribute note of clk : signal is "port";
  signal r : std_logic;
  attribute note of r : signal is "register";
  attribute note of no_such : signal is "none";                 -- error
  constant c : integer := 1;
  attribute note of c : constant is "one";
  attribute note of no_const : constant is "none";              -- error
  attribute note of u : label is "instance";
  attribute note of rtl : architecture is "rtl";
begin
  u: process (clk)
  begin
    if rising_edge(clk) then
      r <= d;
    end if;
  end process;
  q <= r;
end architecture;
