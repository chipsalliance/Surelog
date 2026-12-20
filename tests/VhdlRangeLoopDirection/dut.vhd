-- for i in r'range, r declared (p'length - 1 downto 0) from an
-- unconstrained formal p, runs downward; over r'reverse_range, upward
-- (#4759).  Every check is TRUE.
entity top4 is
  port (x : in bit_vector(3 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;
architecture rtl of top4 is
  function cp (p : bit_vector) return bit_vector is
    variable r : bit_vector(p'length - 1 downto 0);
  begin
    for i in r'range loop
      r(i) := p(i);
    end loop;
    return r;
  end function;
  function cpr (p : bit_vector) return bit_vector is
    variable r : bit_vector(p'length - 1 downto 0);
  begin
    for i in r'reverse_range loop
      r(i) := p(i);
    end loop;
    return r;
  end function;
  function cp2 (p : bit_vector) return bit_vector is
    variable r : bit_vector(p'length - 1 downto 0);
  begin
    for i in 0 to p'length - 1 loop
      r(i) := p(i);
    end loop;
    return r;
  end function;
begin
  check_1 <= cp(x) = x;
  check_2 <= cpr(x) = x;
  check_3 <= cp2(x) = x;
end architecture;
