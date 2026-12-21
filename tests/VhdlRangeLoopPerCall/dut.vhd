-- for i in r'range, r's range the one of an unconstrained formal x --
-- r declared (x'range) or x'subtype, an alias declared (x'reverse_range) --
-- runs in x's direction, the actual's, for an ascending actual and a
-- descending one alike (#4767).  A range declared (x'length - 1 downto 0)
-- keeps its own direction (#4759).  Every check is TRUE.
entity top is
  port (a : in bit_vector(0 to 3); d : in bit_vector(3 downto 0);
        check_1, check_2, check_3, check_4, check_5, check_6,
        check_7, check_8, check_9, check_10 : out boolean);
end entity;
architecture rtl of top is
  -- r declared (x'range).
  function inv (x : bit_vector) return bit_vector is
    variable r : bit_vector(x'range);
  begin
    for i in r'range loop
      r(i) := not x(i);
    end loop;
    return r;
  end function;
  -- r declared x'subtype.
  function inv_st (x : bit_vector) return bit_vector is
    variable r : x'subtype;
  begin
    for i in r'range loop
      r(i) := not x(i);
    end loop;
    return r;
  end function;
  -- An alias declared (x'reverse_range): the bit reversal.
  function rev (x : bit_vector) return bit_vector is
    alias xa : bit_vector(x'reverse_range) is x;
    variable r : bit_vector(x'range);
  begin
    for i in xa'range loop
      r(i) := xa(i);
    end loop;
    return r;
  end function;
  -- r declared (x'range), over r'reverse_range: the first element visited
  -- is x'right.
  function first_of_reverse (x : bit_vector) return bit is
    variable r : bit_vector(x'range);
    variable f : bit := '0';
    variable seen : boolean := false;
  begin
    for i in r'reverse_range loop
      if not seen then f := x(i); seen := true; end if;
    end loop;
    return f;
  end function;
  -- A range declared (x'length - 1 downto 0): downward whatever x's
  -- direction (#4759).
  function cp (x : bit_vector) return bit_vector is
    variable r : bit_vector(x'length - 1 downto 0);
    variable xn : bit_vector(x'length - 1 downto 0);
  begin
    xn := x;
    for i in r'range loop
      r(i) := not xn(i);
    end loop;
    return r;
  end function;
begin
  check_1 <= inv(a) = not a;
  check_2 <= inv(d) = not d;
  check_3 <= inv_st(a) = not a;
  check_4 <= inv_st(d) = not d;
  check_5 <= rev(a) = (a(3), a(2), a(1), a(0));
  check_6 <= rev(d) = (d(0), d(1), d(2), d(3));
  check_7 <= first_of_reverse(a) = a(3);
  check_8 <= first_of_reverse(d) = d(0);
  check_9 <= cp(a) = not a;
  check_10 <= cp(d) = not d;
end architecture;
