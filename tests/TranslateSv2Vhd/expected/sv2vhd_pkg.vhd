-- Written by Surelog -sv2vhd: the functions its translations call.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package sv2vhd_pkg is
  function sv_u(x : std_logic_vector) return unsigned;
  function sv_u(x : std_logic) return unsigned;
  function sv_u(x : boolean) return unsigned;
  function sv_int(v : integer; n : natural) return unsigned;
  function sv_intu(v : integer; n : natural) return unsigned;
  function sv_true(x : unsigned) return boolean;
  function sv_bit(x : unsigned) return std_logic;
  function sv_sel(c, a, b : unsigned) return unsigned;
  function sv_truth(x : unsigned) return unsigned;
  function sv_is1(x : unsigned) return boolean;
  function sv_lnot(a : unsigned) return unsigned;
  function sv_land(a, b : unsigned) return unsigned;
  function sv_lor(a, b : unsigned) return unsigned;
  function sv_eq(a, b : unsigned) return unsigned;
  function sv_ne(a, b : unsigned) return unsigned;
  function sv_ceq(a, b : unsigned) return unsigned;
  function sv_cne(a, b : unsigned) return unsigned;
  function sv_lt(a, b : unsigned) return unsigned;
  function sv_lts(a, b : unsigned) return unsigned;
  function sv_les(a, b : unsigned) return unsigned;
  function sv_gts(a, b : unsigned) return unsigned;
  function sv_ges(a, b : unsigned) return unsigned;
  function sv_le(a, b : unsigned) return unsigned;
  function sv_gt(a, b : unsigned) return unsigned;
  function sv_ge(a, b : unsigned) return unsigned;
  function sv_eq(a, b : integer) return boolean;
  function sv_ne(a, b : integer) return boolean;
  function sv_ceq(a, b : integer) return boolean;
  function sv_cne(a, b : integer) return boolean;
  function sv_lt(a, b : integer) return boolean;
  function sv_le(a, b : integer) return boolean;
  function sv_gt(a, b : integer) return boolean;
  function sv_ge(a, b : integer) return boolean;
  function sv_and(x : unsigned) return unsigned;
  function sv_or(x : unsigned) return unsigned;
  function sv_xor(x : unsigned) return unsigned;
  function sv_neg(x : unsigned) return unsigned;
  function sv_div(a, b : unsigned) return unsigned;
  function sv_divs(a, b : unsigned) return unsigned;
  function sv_mods(a, b : unsigned) return unsigned;
  function sv_mod(a, b : unsigned) return unsigned;
  function sv_shl(x, n : unsigned) return unsigned;
  function sv_shr(x, n : unsigned) return unsigned;
  function sv_sra(x, n : unsigned) return unsigned;
  function sv_rep(x : unsigned; n : natural) return unsigned;
  function sv_bitsel(x : std_logic_vector; i : unsigned) return std_logic;
  function sv_in(x : std_logic_vector; i : unsigned) return boolean;
  function sv_known(a : unsigned) return boolean;
  function sv_clog2(v : integer) return integer;
  function sv_2s(x : unsigned) return unsigned;
  function sv_fmt_d(x : unsigned; s : boolean; w : integer) return string;
  function sv_fmt_r(x : unsigned; b : positive; w : integer) return string;
  function sv_fmt_c(x : unsigned) return string;
end package sv2vhd_pkg;

package body sv2vhd_pkg is
  -- Whether every bit is 0 or 1.
  function sv_known(a : unsigned) return boolean is
  begin
    for i in a'range loop
      if not (a(i) = '0' or a(i) = '1') then
        return false;
      end if;
    end loop;
    return true;
  end function;

  function sv_known(a, b : unsigned) return boolean is
  begin
    return sv_known(a) and sv_known(b);
  end function;

  function sv_u(x : std_logic_vector) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
  begin
    r := unsigned(x);
    return r;
  end function;

  function sv_u(x : std_logic) return unsigned is
    variable r : unsigned(0 downto 0);
  begin
    r(0) := x;
    return r;
  end function;

  function sv_u(x : boolean) return unsigned is
  begin
    if x then
      return "1";
    end if;
    return "0";
  end function;

  -- The low n bits of v, two's complement.
  function sv_int(v : integer; n : natural) return unsigned is
    variable r : unsigned(n - 1 downto 0);
    variable s : unsigned(31 downto 0);
  begin
    s := unsigned(to_signed(v, 32));
    for i in r'range loop
      if i < 32 then
        r(i) := s(i);
      else
        r(i) := s(31);
      end if;
    end loop;
    return r;
  end function;

  -- An integer as n bits in an unsigned context: its 32 bits,
  -- zero-extended (IEEE 1800-2017 11.8.2).
  function sv_intu(v : integer; n : natural) return unsigned is
  begin
    return resize(unsigned(to_signed(v, 32)), n);
  end function;

  function sv_true(x : unsigned) return boolean is
  begin
    for i in x'range loop
      if x(i) = '1' then
        return true;
      end if;
    end loop;
    return false;
  end function;

  function sv_bit(x : unsigned) return std_logic is
  begin
    return x(x'right);
  end function;

  -- The value of a 2-state type: an X or Z bit is 0 (6.24.1).
  function sv_2s(x : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
    alias v : unsigned(x'length - 1 downto 0) is x;
  begin
    for i in r'range loop
      if v(i) = '1' then
        r(i) := '1';
      else
        r(i) := '0';
      end if;
    end loop;
    return r;
  end function;

  -- c ? a : b; an X condition merges a and b, bit by bit.
  function sv_sel(c, a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
    variable x : unsigned(a'length - 1 downto 0) := a;
    variable y : unsigned(b'length - 1 downto 0) := b;
  begin
    if c(c'right) = '1' then
      return a;
    elsif c(c'right) = '0' then
      return b;
    end if;
    for i in r'range loop
      if x(i) = y(i) and (x(i) = '0' or x(i) = '1') then
        r(i) := x(i);
      else
        r(i) := 'X';
      end if;
    end loop;
    return r;
  end function;

  -- '1' when a bit is 1, '0' when all are 0, 'X' otherwise.
  function sv_truth(x : unsigned) return unsigned is
    variable unknown : boolean := false;
  begin
    for i in x'range loop
      if x(i) = '1' then
        return "1";
      elsif not (x(i) = '0') then
        unknown := true;
      end if;
    end loop;
    if unknown then
      return "X";
    end if;
    return "0";
  end function;

  function sv_is1(x : unsigned) return boolean is
  begin
    return x(x'right) = '1';
  end function;

  function sv_lnot(a : unsigned) return unsigned is
  begin
    if a(a'right) = '1' then
      return "0";
    elsif a(a'right) = '0' then
      return "1";
    end if;
    return "X";
  end function;

  function sv_land(a, b : unsigned) return unsigned is
  begin
    if a(a'right) = '0' or b(b'right) = '0' then
      return "0";
    elsif a(a'right) = '1' and b(b'right) = '1' then
      return "1";
    end if;
    return "X";
  end function;

  function sv_lor(a, b : unsigned) return unsigned is
  begin
    if a(a'right) = '1' or b(b'right) = '1' then
      return "1";
    elsif a(a'right) = '0' and b(b'right) = '0' then
      return "0";
    end if;
    return "X";
  end function;

  -- A relation of an X or Z bit is X.
  function sv_eq(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a = b);
  end function;

  function sv_ne(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a /= b);
  end function;

  function sv_ceq(a, b : unsigned) return unsigned is
  begin
    return sv_u(std_logic_vector(a) = std_logic_vector(b));
  end function;

  function sv_cne(a, b : unsigned) return unsigned is
  begin
    return sv_u(std_logic_vector(a) /= std_logic_vector(b));
  end function;

  function sv_lt(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a < b);
  end function;

  function sv_lts(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) < signed(b));
  end function;

  function sv_les(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) <= signed(b));
  end function;

  function sv_gts(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) > signed(b));
  end function;

  function sv_ges(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(signed(a) >= signed(b));
  end function;

  function sv_le(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a <= b);
  end function;

  function sv_gt(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a > b);
  end function;

  function sv_ge(a, b : unsigned) return unsigned is
  begin
    if not sv_known(a, b) then
      return "X";
    end if;
    return sv_u(a >= b);
  end function;

  function sv_eq(a, b : integer) return boolean is
  begin
    return a = b;
  end function;

  function sv_ne(a, b : integer) return boolean is
  begin
    return a /= b;
  end function;

  function sv_ceq(a, b : integer) return boolean is
  begin
    return a = b;
  end function;

  function sv_cne(a, b : integer) return boolean is
  begin
    return a /= b;
  end function;

  function sv_lt(a, b : integer) return boolean is
  begin
    return a < b;
  end function;

  function sv_le(a, b : integer) return boolean is
  begin
    return a <= b;
  end function;

  function sv_gt(a, b : integer) return boolean is
  begin
    return a > b;
  end function;

  function sv_ge(a, b : integer) return boolean is
  begin
    return a >= b;
  end function;

  function sv_and(x : unsigned) return unsigned is
    variable r : std_logic := '1';
  begin
    for i in x'range loop
      r := r and x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_or(x : unsigned) return unsigned is
    variable r : std_logic := '0';
  begin
    for i in x'range loop
      r := r or x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_xor(x : unsigned) return unsigned is
    variable r : std_logic := '0';
  begin
    for i in x'range loop
      r := r xor x(i);
    end loop;
    return sv_u(r);
  end function;

  function sv_neg(x : unsigned) return unsigned is
  begin
    return (not x) + 1;
  end function;

  -- A division by zero is X.
  function sv_div(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := resize(a / b, a'length);
    return r;
  end function;

  -- Signed division truncates toward zero; the remainder has the sign of
  -- the dividend (VHDL's rem), as in SystemVerilog.
  function sv_divs(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if not sv_known(a, b) or b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := unsigned(resize(signed(a) / signed(b), a'length));
    return r;
  end function;

  function sv_mods(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if not sv_known(a, b) or b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := unsigned(resize(signed(a) rem signed(b), a'length));
    return r;
  end function;

  function sv_mod(a, b : unsigned) return unsigned is
    variable r : unsigned(a'length - 1 downto 0);
  begin
    if b = 0 then
      r := (others => 'X');
      return r;
    end if;
    r := resize(a rem b, a'length);
    return r;
  end function;

  -- A shift by n >= the width gives zeros.
  function sv_shl(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0) := (others => '0');
  begin
    if n < x'length then
      r := shift_left(x, to_integer(n));
    end if;
    return r;
  end function;

  function sv_shr(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0) := (others => '0');
  begin
    if n < x'length then
      r := shift_right(x, to_integer(n));
    end if;
    return r;
  end function;

  -- Arithmetic shift right: the sign bit fills (all of it from a shift
  -- of the width or more).
  function sv_sra(x, n : unsigned) return unsigned is
    variable r : unsigned(x'length - 1 downto 0);
  begin
    r := unsigned(shift_right(signed(x), x'length - 1));
    if n < x'length then
      r := unsigned(shift_right(signed(x), to_integer(n)));
    end if;
    return r;
  end function;

  function sv_rep(x : unsigned; n : natural) return unsigned is
    variable r : unsigned(n * x'length - 1 downto 0);
  begin
    for i in 0 to n - 1 loop
      r((i + 1) * x'length - 1 downto i * x'length) := x;
    end loop;
    return r;
  end function;

  -- A bit beyond the vector is X.
  function sv_bitsel(x : std_logic_vector; i : unsigned) return std_logic is
  begin
    if sv_in(x, i) then
      return x(to_integer(i));
    end if;
    return 'X';
  end function;

  function sv_in(x : std_logic_vector; i : unsigned) return boolean is
  begin
    if not sv_known(i) then
      return false;
    end if;
    return i <= x'high and i >= x'low;
  end function;

  function sv_clog2(v : integer) return integer is
    variable r : integer := 0;
  begin
    while 2 ** r < v loop
      r := r + 1;
    end loop;
    return r;
  end function;

  -- The decimal digits of a known value.
  function sv_dec(x : unsigned) return string is
    variable v : unsigned(x'length - 1 downto 0) := x;
    variable r : string(1 to x'length / 3 + 2);
    variable k : natural := r'high;
  begin
    loop
      r(k) := character'val(character'pos('0') + to_integer(v mod 10));
      k := k - 1;
      v := v / 10;
      exit when v = 0;
    end loop;
    return r(k + 1 to r'high);
  end function;

  -- The number of decimal digits of a known value.
  function sv_ndig(x : unsigned) return natural is
    variable v : unsigned(x'length - 1 downto 0) := x;
    variable k : natural := 0;
  begin
    loop
      k := k + 1;
      v := v / 10;
      exit when v = 0;
    end loop;
    return k;
  end function;

  function sv_pad(t : string; w : natural; c : character) return string is
  begin
    if t'length >= w then
      return t;
    end if;
    return (1 to w - t'length => c) & t;
  end function;

  -- $display's %d of x (IEEE 1800-2023 21.2.1.3): right-justified in w
  -- characters, of w < 0 the width of the largest value of its bits (and
  -- a sign if signed); x if all its bits are X, X if some, z and Z of Z.
  function sv_fmt_d(x : unsigned; s : boolean; w : integer) return string is
    constant n : natural := x'length;
    variable v : unsigned(n - 1 downto 0);
    variable nx, nz : natural := 0;
    variable width : natural;
  begin
    if n = 0 then
      return "0";
    end if;
    for i in x'range loop
      case x(i) is
        when '0' | '1' | 'L' | 'H' => null;
        when 'Z' => nz := nz + 1;
        when others => nx := nx + 1;
      end case;
    end loop;
    if w >= 0 then
      width := w;
    elsif s then
      width := sv_ndig(shift_left(to_unsigned(1, n), n - 1)) + 1;
    else
      width := sv_ndig((n - 1 downto 0 => '1'));
    end if;
    if nx = n then
      return sv_pad("x", width, ' ');
    elsif nx > 0 then
      return sv_pad("X", width, ' ');
    elsif nz = n then
      return sv_pad("z", width, ' ');
    elsif nz > 0 then
      return sv_pad("Z", width, ' ');
    end if;
    v := unsigned(to_x01(std_logic_vector(x)));
    if s and v(n - 1) = '1' then
      return sv_pad("-" & sv_dec((not v) + 1), width, ' ');
    end if;
    return sv_pad(sv_dec(v), width, ' ');
  end function;

  -- %b, %o, %h of x, b bits a digit: all its digits, or of w = 0 without
  -- the leading zeros; a digit x if all its bits are X, X if some, z and Z
  -- of Z (IEEE 1800-2023 21.2.1.3).
  function sv_fmt_r(x : unsigned; b : positive; w : integer) return string is
    constant n : natural := x'length;
    constant nd : natural := (n + b - 1) / b;
    constant hex : string(1 to 16) := "0123456789abcdef";
    variable v : std_logic_vector(nd * b - 1 downto 0) := (others => '0');
    variable r : string(1 to nd);
    variable nx, nz, m, d : natural;
  begin
    if n = 0 then
      return "0";
    end if;
    v(n - 1 downto 0) := std_logic_vector(x);
    for i in 0 to nd - 1 loop
      nx := 0;
      nz := 0;
      d := 0;
      m := b;
      if i = 0 and n mod b /= 0 then
        m := n mod b;
      end if;
      for j in 0 to m - 1 loop
        case v((nd - 1 - i) * b + j) is
          when '0' | 'L' => null;
          when '1' | 'H' => d := d + 2 ** j;
          when 'Z' => nz := nz + 1;
          when others => nx := nx + 1;
        end case;
      end loop;
      if nx = m then
        r(i + 1) := 'x';
      elsif nx > 0 then
        r(i + 1) := 'X';
      elsif nz = m then
        r(i + 1) := 'z';
      elsif nz > 0 then
        r(i + 1) := 'Z';
      else
        r(i + 1) := hex(d + 1);
      end if;
    end loop;
    if w = 0 then
      for i in 1 to nd - 1 loop
        if r(i) /= '0' then
          return r(i to nd);
        end if;
      end loop;
      return r(nd to nd);
    end if;
    return r;
  end function;

  -- %c of x: the character of its low 8 bits.
  function sv_fmt_c(x : unsigned) return string is
    variable v : unsigned(7 downto 0) := (others => '0');
  begin
    if not sv_known(x) then
      return "x";
    end if;
    v := resize(unsigned(to_x01(std_logic_vector(x))), 8);
    return (1 => character'val(to_integer(v)));
  end function;
end package body sv2vhd_pkg;
