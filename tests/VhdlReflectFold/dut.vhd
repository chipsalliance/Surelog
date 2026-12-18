-- std.reflection mirrors of types fold under -synth (#4636): T'reflect
-- and the queries of the variables that hold a mirror are constants, the
-- mirror variables are not declared, and every check_<n> is TRUE.  The
-- second process has uses that do not fold, which stay reported (u_<n>).
-- nvc reads astm.low(2) and astm.high(2) of dimension 1, and the bounds of
-- an enumeration subtype as its type's: it finds check_1 and check_3 FALSE.
use std.reflection.all;

entity reflect_fold is
  port (k     : in  bit;
        sel   : in  integer range 0 to 3;
        y     : out bit;
        check_1, check_2, check_3, check_4, check_5, check_6, check_7,
        check_8, check_9, check_10, check_11 : out boolean;
        u_1, u_2, u_3, u_4 : out boolean);
end entity;

architecture a of reflect_fold is
  type myint_t is range -5 to 5;
  type m_t is array (1 to 2, 7 downto 4) of bit;
  type e_t is (aa, bb, cc, dd);
  subtype se_t is e_t range bb to cc;
  type dist is range 0 to 1000
    units
      mm;
      cm = 10 mm;
      m = 100 cm;
    end units;
  type rec is record
    x : integer;
    y : bit_vector(3 downto 0);
  end record;
  type v_t is array (0 to 7) of rec;

  impure function width_of return natural is
    variable astm : array_subtype_mirror;
  begin
    astm := m_t'reflect.to_array;
    return natural(astm.length(1) * astm.length(2));
  end function;
begin
  y <= k;

  process (k, sel)
    variable stm  : subtype_mirror;
    variable astm : array_subtype_mirror;
    variable estm : enumeration_subtype_mirror;
    variable istm : integer_subtype_mirror;
    variable pstm : physical_subtype_mirror;
    variable rstm : record_subtype_mirror;
    variable evm  : enumeration_value_mirror;
  begin
    -- A multidimensional array.
    stm := m_t'reflect;
    astm := stm.to_array;
    check_1 <= stm.get_type_class = CLASS_ARRAY and astm.dimensions = 2
               and astm.left(1) = 1 and astm.right(1) = 2
               and astm.left(2) = 7 and astm.right(2) = 4
               and not astm.ascending(2) and astm.ascending(1)
               and astm.length(2) = 4 and astm.low(2) = 4
               and astm.high(2) = 7
               and astm.element_subtype.get_type_class = CLASS_ENUMERATION;

    -- The same variable, reassigned: an enumeration type and a subtype.
    stm := e_t'reflect;
    estm := stm.to_enumeration;
    evm := estm.right;
    check_2 <= stm.get_type_class = CLASS_ENUMERATION and estm.length = 4
               and estm.ascending and evm.pos = 3 and evm.image = "dd"
               and estm.enumeration_literal(1).image = "bb"
               and estm.enumeration_literal("cc").pos = 2;
    estm := se_t'reflect.to_enumeration;
    check_3 <= estm.length = 2 and estm.left.pos = 1 and estm.high.image = "cc";

    -- An integer and a physical type.
    istm := myint_t'reflect.to_integer;
    check_4 <= myint_t'reflect.get_type_class = CLASS_INTEGER
               and istm.left.value = -5 and istm.high.value = 5
               and istm.length = 11 and istm.right.image = "5";
    pstm := dist'reflect.to_physical;
    check_5 <= dist'reflect.get_type_class = CLASS_PHYSICAL
               and pstm.units_length = 3 and pstm.right.value = 1000
               and pstm.length = 1001 and pstm.ascending;

    -- A record, and an array of records.
    rstm := rec'reflect.to_record;
    check_6 <= rstm.length = 2 and rstm.element_index("y") = 1
               and rstm.element_subtype("y").to_array.length = 4
               and rstm.element_subtype(0).get_type_class = CLASS_INTEGER;
    check_7 <= v_t'reflect.to_array.element_subtype.get_type_class
               = CLASS_RECORD;

    -- Known after a branch whose alternatives agree, not after one whose
    -- alternatives differ; a loop's assignments are not known after it.
    if k = '1' then
      stm := boolean'reflect;
    elsif sel = 2 then
      stm := boolean'reflect;
      astm := m_t'reflect.to_array;
    else
      stm := boolean'reflect;
    end if;
    check_8 <= stm.get_type_class = CLASS_ENUMERATION
               and stm.to_enumeration.length = 2;
    case sel is
      when 0 => astm := m_t'reflect.to_array;
      when others => astm := v_t'reflect.to_array;
    end case;
    astm := v_t'reflect.to_array;
    for i in 1 to 2 loop
      astm := v_t'reflect.to_array;
    end loop;
    astm := m_t'reflect.to_array;
    check_9 <= astm.dimensions = 2;

    -- In a function.
    check_10 <= width_of = 8;

    -- A subtype of integer.
    check_11 <= integer'reflect.get_type_class = CLASS_INTEGER
                and real'reflect.get_type_class = CLASS_FLOATING
                and time'reflect.get_type_class = CLASS_PHYSICAL
                and character'reflect.to_enumeration.length = 256;
  end process;

  -- Uses that do not fold: built as written, and reported.
  process (k)
    procedure is_array (variable m : inout subtype_mirror;
                        variable b : out boolean) is
    begin
      b := m.get_type_class = CLASS_ARRAY;
    end procedure;
    variable b    : boolean;
    variable n    : integer;
    variable stm  : subtype_mirror;
    variable stm2 : subtype_mirror;
    variable vm   : value_mirror;
    variable astm : array_subtype_mirror;
  begin
    -- Of a branch whose alternatives differ.
    if k = '1' then
      stm := boolean'reflect;
    else
      stm := m_t'reflect;
    end if;
    u_1 <= stm.get_type_class = CLASS_ENUMERATION;
    -- An actual.
    stm2 := m_t'reflect;
    is_array(stm2, b);
    u_2 <= b;
    -- A mirror of a value.
    n := 3;
    vm := n'reflect;
    u_3 <= vm.get_value_class = CLASS_INTEGER;
    -- Assigned in a loop.
    for i in 1 to 2 loop
      astm := m_t'reflect.to_array;
    end loop;
    u_4 <= astm.dimensions = 2;
  end process;
end architecture;
