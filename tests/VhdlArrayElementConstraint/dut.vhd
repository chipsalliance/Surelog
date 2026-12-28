-- An index constraint that is not part of the type mark's name, followed by
-- array element constraints (LRM 6.3): T(0 to 1, 0 to 1)(3 downto 0).  The
-- element of the subtype is constrained, as it is in the 1-D form
-- T(0 to 1)(3 downto 0), whose constraints are parts of the name (#4943).
package p is
  type slv_1_t is array (natural range <>) of bit_vector;
  type slv_2_t is array (natural range <>, natural range <>) of bit_vector;
  type slv_3_t is array (natural range <>, natural range <>,
                         natural range <>) of bit_vector;
  -- 1-D: unchanged.
  subtype v_t is slv_1_t(0 to 1)(3 downto 0);
  -- 2-D, 3-D.
  subtype m_t is slv_2_t(0 to 1, 0 to 1)(3 downto 0);
  subtype c_t is slv_3_t(0 to 1, 0 to 1, 0 to 1)(5 downto 0);
  -- An unconstrained index, a constrained element.
  subtype o_t is slv_2_t(open)(2 downto 0);
  -- A 1-D array of 2-D arrays: the second index constraint is a level of
  -- its own.
  type mats_t is array (natural range <>) of slv_2_t;
  subtype ms_t is mats_t(0 to 1)(0 to 1, 0 to 2)(7 downto 0);
  -- Records: (value(3 downto 0), tag(1 to 2)) parses as an index
  -- constraint, and is the record constraint of the elements.
  type rec_t is record
    value : bit_vector;
    tag   : bit_vector;
  end record;
  type rtab_t is array (natural range <>, natural range <>) of rec_t;
  subtype rt_t is rtab_t(0 to 1, 0 to 1)(value(3 downto 0), tag(1 to 2));
  function first_of (arg0 : m_t) return m_t;
end package;

package body p is
  -- arg0'subtype: the subtype of the formal, element included.
  function first_of (arg0 : m_t) return m_t is
    variable retval : arg0'subtype;
  begin
    for i in retval'range(1) loop
      for j in retval'range(2) loop
        retval(i, j) := arg0(0, 0);
      end loop;
    end loop;
    return retval;
  end function;
end package body;

use work.p.all;

entity dut is
  port (
    a  : in  bit_vector(3 downto 0);
    b  : in  bit_vector(5 downto 0);
    y1 : out bit_vector(3 downto 0);
    y2 : out bit_vector(3 downto 0);
    y3 : out bit_vector(5 downto 0);
    y4 : out bit_vector(3 downto 0);
    y5 : out bit_vector(3 downto 0);
    l1 : out integer;
    l2 : out integer;
    l3 : out integer;
    l4 : out integer;
    l5 : out integer;
    l6 : out integer);
end entity;

architecture rtl of dut is
  signal rs : rt_t;
begin
  process (all)
    variable v : v_t;
    variable m : m_t;
    variable c : c_t;
    variable r : rt_t;
  begin
    v(1) := a;
    y1 <= v(1);
    m(0, 1) := a;
    y2 <= m(0, 1);
    c(1, 0, 1) := b;
    y3 <= c(1, 0, 1);
    m(0, 0) := a;
    m := first_of(m);
    y4 <= m(1, 1);
    r(1, 0).value := a;
    y5 <= r(1, 0).value;
  end process;
  l1 <= v_t'element'length;
  l2 <= m_t'element'length;
  l3 <= c_t'element'length;
  l4 <= o_t'element'length;
  l5 <= ms_t'element'element'length;
  l6 <= rs(0, 0).value'length + 10 * rs(0, 0).tag'length;
end architecture;
