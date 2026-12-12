-- Not read through -y: it does not declare an entity named misnamed.
entity elsewhere is
  port (y : out bit);
end entity;
architecture rtl of elsewhere is begin y <= '1'; end architecture;
