-- -synth (#4792): a process that runs once, through what the synthesis
-- subset drops, is built as the values it leaves on its signals; a range
-- bound computed by an impure function, and a pure function computed
-- through reals, fold to their values.
entity dut is
  port (prot_ok, access_ok, file_ok, real_ok : out boolean;
        bound : out integer);
end entity;
architecture test of dut is
  type counter_t is protected
    procedure add(x : in integer; total : out integer);
    impure function value return natural;
  end protected;
  type counter_t is protected body
    variable val : natural := 0;
    procedure add(x : in integer; total : out integer) is
    begin
      val := val + x;
      total := val;
    end procedure;
    impure function value return natural is
    begin
      return val;
    end function;
  end protected body;
  shared variable c, count : counter_t;
  impure function get_right return integer is
    variable t : integer;
  begin
    count.add(1, t);
    return 42;
  end function;
  type real_vector is array (natural range <>) of real;
  constant results : real_vector := (52.6, 16.7, 1.832);
  function foo(x : integer) return real is
  begin
    return results(x);
  end function;
  function get_it return integer is
  begin
    return integer(foo(1));
  end function;
  type ft is file of integer;
begin
  protected_methods : process (all) is
    variable t : integer;
  begin
    c.add(3, t);
    c.add(4, t);
    prot_ok <= t = 7 and c.value = 7;
  end process;

  access_values : process (all) is
    type node;
    type node_ptr is access node;
    type node is record
      v : integer;
      nxt : node_ptr;
    end record;
    variable head : node_ptr;
  begin
    head := new node'(v => 1, nxt => null);
    head := new node'(v => 2, nxt => head);
    access_ok <= head.v = 2 and head.nxt.v = 1 and head.nxt.nxt = null;
  end process;

  file_round_trip : process (all) is
    file f : ft;
    variable v : integer;
  begin
    file_open(f, "test.bin", write_mode);
    write(f, 42);
    file_close(f);
    file_open(f, "test.bin", read_mode);
    read(f, v);
    file_ok <= v = 42 and endfile(f);
    file_close(f);
  end process;

  real_function : process (all) is
  begin
    real_ok <= get_it = 17;
  end process;

  impure_bound : process (all) is
    variable x : integer range 1 to get_right;
  begin
    bound <= x'subtype'right;
  end process;
end architecture;
