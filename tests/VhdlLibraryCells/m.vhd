-- Analyzed into mylib by lib.map, which is read without -map.
entity m is
  port (a : in bit; y : out bit);
end entity;
architecture rtl of m is begin y <= a xor '1'; end architecture;
