-- MixedLangCob sv_top_vhdl_boolean_vector: a VHDL entity with ports of the
-- VHDL-2008 STD.STANDARD array type BOOLEAN_VECTOR (ascending, 0 to 3):
-- it returns the element-wise `and` of its inputs, their reduction and
-- the input reversed.
entity bvec is
  port (x, y : in  boolean_vector(0 to 3);
        z    : out boolean_vector(0 to 3);
        r    : out boolean_vector(0 to 3);
        any  : out boolean);
end entity;

architecture rtl of bvec is
begin
  z <= x and y;
  any <= or x;
  process (all) is
  begin
    for i in x'range loop
      r(3 - i) <= x(i);
    end loop;
  end process;
end architecture;
