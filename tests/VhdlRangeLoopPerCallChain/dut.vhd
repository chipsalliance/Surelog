-- for i in r'range, r at the end of a chain of declarations over the range
-- of an unconstrained formal x -- t2 declared (t1'range), t1 (x'range) or
-- (x'reverse_range) or x'subtype, a constant declared (t2'range) -- runs
-- in x's direction, the actual's, for an ascending actual and a descending
-- one alike (#4769, a follow-up of #4767).  Every check is TRUE.
entity top is
  port (a : in bit_vector(0 to 3); d : in bit_vector(3 downto 0);
        check_1, check_2, check_3, check_4, check_5, check_6,
        check_7, check_8, check_9, check_10 : out boolean);
end entity;
architecture rtl of top is
  -- two hops: t2 declared (t1'range), t1 declared (x'range).
  function inv2 (x : bit_vector) return bit_vector is
    variable t1 : bit_vector(x'range);
    variable t2 : bit_vector(t1'range);
  begin
    for i in t2'range loop
      t2(i) := not x(i);
    end loop;
    return t2;
  end function;
  -- the first element visited over t2'range, t2 over t1 over x: x'left.
  function first2 (x : bit_vector) return bit is
    variable t1 : bit_vector(x'range);
    variable t2 : bit_vector(t1'range);
    variable f : bit := '0';
    variable seen : boolean := false;
  begin
    for i in t2'range loop
      if not seen then f := x(i); seen := true; end if;
    end loop;
    return f;
  end function;
  -- t2 declared (t1'range), t1 declared (x'reverse_range): x'right first.
  function firstrev (x : bit_vector) return bit is
    variable t1 : bit_vector(x'reverse_range);
    variable t2 : bit_vector(t1'range);
    variable f : bit := '0';
    variable seen : boolean := false;
  begin
    for i in t2'range loop
      if not seen then f := x(i); seen := true; end if;
    end loop;
    return f;
  end function;
  -- a constant over t2'range, t2 over t1'range, t1 x'subtype.
  function invc (x : bit_vector) return bit_vector is
    variable t1 : x'subtype;
    variable t2 : bit_vector(t1'range);
    constant c : bit_vector(t2'range) := x;
    variable r : bit_vector(x'range);
  begin
    for i in c'range loop
      r(i) := not c(i);
    end loop;
    return r;
  end function;
  -- the first element visited over c'reverse_range: x'right.
  function firstc (x : bit_vector) return bit is
    variable t1 : x'subtype;
    constant c : bit_vector(t1'range) := x;
    variable f : bit := '0';
    variable seen : boolean := false;
  begin
    for i in c'reverse_range loop
      if not seen then f := c(i); seen := true; end if;
    end loop;
    return f;
  end function;
begin
  check_1 <= inv2(a) = not a;
  check_2 <= inv2(d) = not d;
  check_3 <= first2(a) = a(0);
  check_4 <= first2(d) = d(3);
  check_5 <= firstrev(a) = a(3);
  check_6 <= firstrev(d) = d(0);
  check_7 <= invc(a) = not a;
  check_8 <= invc(d) = not d;
  check_9 <= firstc(a) = a(3);
  check_10 <= firstc(d) = d(0);
end architecture;
