// Translated from VHDL by Surelog -vhd2sv: tb.vhd

package pk;
  typedef class int_ptr;
  class int_ptr;
    int v;
    static function int_ptr make(input int x);
      int_ptr p = new;
      p.v = x;
      return p;
    endfunction
    static function int_ptr make0();
      int_ptr p = new;
      return p;
    endfunction
    static function int_ptr chk(input int_ptr p);
      if (p == null) $fatal(1, "null access dereference");
      return p;
    endfunction
  endclass
endpackage

module tb
  import pk::*;
 (
);
  timeunit 1fs;
  timeprecision 1fs;
  typedef class cell_ptr;
  typedef struct {
    int value;
    cell_ptr next_cell;
  } \cell ;
  class cell_ptr;
    \cell  v;
    static function cell_ptr make(input \cell  x);
      cell_ptr p = new;
      p.v = x;
      return p;
    endfunction
    static function cell_ptr make0();
      cell_ptr p = new;
      return p;
    endfunction
    static function cell_ptr chk(input cell_ptr p);
      if (p == null) $fatal(1, "null access dereference");
      return p;
    endfunction
  endclass
  typedef int_ptr ptr_arr [0:2];
  cell_ptr head;
  cell_ptr c;
  int_ptr p;
  int_ptr q;
  ptr_arr a;
  int n = -2147483648;
  int sum = -2147483648;
  always begin
    for (int i = 1; (i <= 4); i = (i + 1))
      begin
        head = cell_ptr::make('{(i * 10), head});
      end
    c = head;
    n = 0;
    sum = 0;
    while ((c != null))
      begin
        n = (n + 1);
        sum = (sum + cell_ptr::chk(c).v.value);
        c = cell_ptr::chk(c).v.next_cell;
      end
    $display("list %0d %0d", n, sum);
    cell_ptr::chk(cell_ptr::chk(head).v.next_cell).v.value = 99;
    $display("second %0d", cell_ptr::chk(cell_ptr::chk(head).v.next_cell).v.value);
    cell_ptr::chk(head).v.value = 7;
    $display("first %0d", cell_ptr::chk(head).v.value);
    p = int_ptr::make(5);
    q = p;
    int_ptr::chk(q).v = (int_ptr::chk(q).v + 1);
    $display("shared %0d %s", int_ptr::chk(p).v, ((p == q) ? string'("true") : string'("false")));
    q = int_ptr::make(-2147483648);
    $display("new %0d %s", int_ptr::chk(q).v, ((p == q) ? string'("true") : string'("false")));
    p = null;
    $display("deallocated %s", ((p == null) ? string'("true") : string'("false")));
    for (int i = 0; (i <= 2); i = (i + 1))
      begin
        a[i] = int_ptr::make((i * i));
      end
    $display("array %0d", int_ptr::chk(a[2]).v);
    wait (1'b0);
  end
endmodule
