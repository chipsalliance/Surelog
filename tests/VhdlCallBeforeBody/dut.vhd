-- A subprogram is not called during elaboration before its body is
-- elaborated (LRM 2008 14.4.2.1).
package calls is
  function size return natural;
  function width(n : natural) return natural;
  function later return natural;
  function res(v : bit_vector) return bit;
  constant c_size : natural := size + 1;                  -- error
  subtype narrow is natural range 0 to width(3);          -- error
  subtype rbit is res bit;                                -- resolution function
  procedure p(n : natural := later);                      -- a formal default
end package;

package body calls is
  function size return natural is
  begin
    return 4;
  end function;
  constant c_body : natural := later;                     -- error
  constant c_after : natural := size;                     -- after its body
  function width(n : natural) return natural is
  begin
    return n + later;                                     -- not elaborated here
  end function;
  function later return natural is
  begin
    return 1;
  end function;
  function res(v : bit_vector) return bit is
  begin
    return v(v'low);
  end function;
  procedure p(n : natural := later) is
  begin
  end procedure;
end package body;

use work.calls.all;

entity dut is
end entity;

architecture rtl of dut is
  signal s : rbit;
begin
end architecture;
