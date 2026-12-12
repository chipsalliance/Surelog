-- Read through -y cells +libext+.vhd: declares entity u.
entity U is
  port (a : in bit; y : out bit);
end entity;
architecture rtl of u is begin y <= not a; end architecture;
