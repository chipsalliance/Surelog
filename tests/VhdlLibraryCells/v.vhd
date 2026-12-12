-- A -v library cell file.
entity v is
  port (a : in bit; y : out bit);
end entity;
architecture rtl of v is begin y <= a; end architecture;
entity v_unused is
  port (y : out bit);
end entity;
architecture rtl of v_unused is begin y <= '1'; end architecture;
