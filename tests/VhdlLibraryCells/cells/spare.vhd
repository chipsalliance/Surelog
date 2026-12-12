-- Read through -y as well, but nothing instantiates it: not a top.
entity spare is
  port (y : out bit);
end entity;
architecture rtl of spare is begin y <= '0'; end architecture;
