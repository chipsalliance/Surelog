-- One generic function instance per iteration of a for generate, all
-- named f, in an entity an SV generate block instantiates: the call of
-- each iteration is bound to its own iteration's f (#4816).
entity lanes is
  generic (BASE : natural := 0);
  port (x : in integer);
end entity;

architecture rtl of lanes is
  type ivec is array (0 to 3) of integer;
  signal y : ivec;
  function affine generic (M : natural; C : natural)
    parameter (v : integer) return integer is
  begin
    return v * M + C;
  end function;
begin
  g : for i in 0 to 3 generate
    function f is new affine generic map (M => i + 1, C => BASE + i);
  begin
    y(i) <= f(x);
  end generate;
end architecture;
