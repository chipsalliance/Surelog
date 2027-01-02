-- Access types in a testbench, translated by -vhd2sv (Surelog #5056): a
-- linked list of records, NEW of a value and of none, .ALL, a selected
-- name through an access value, NULL, DEALLOCATE, an array of access
-- values, and an access type of a package.
package pk is
  type int_ptr is access integer;
end package;

use work.pk.all;

entity tb is
end;

architecture sim of tb is
begin
  process
    type cell;
    type cell_ptr is access cell;
    type cell is record
      value : integer;
      next_cell : cell_ptr;
    end record;
    type ptr_arr is array (0 to 2) of int_ptr;
    variable head, c : cell_ptr;
    variable p, q : int_ptr;
    variable a : ptr_arr;
    variable n, sum : integer;
  begin
    for i in 1 to 4 loop
      head := new cell'(i * 10, head);
    end loop;
    c := head;
    n := 0;
    sum := 0;
    while c /= null loop
      n := n + 1;
      sum := sum + c.value;
      c := c.next_cell;
    end loop;
    report "list " & integer'image(n) & " " & integer'image(sum);
    head.next_cell.value := 99;
    report "second " & integer'image(head.next_cell.value);
    head.all.value := 7;
    report "first " & integer'image(head.all.value);

    p := new integer'(5);
    q := p;
    q.all := q.all + 1;
    report "shared " & integer'image(p.all) & " " & boolean'image(p = q);
    q := new integer;
    report "new " & integer'image(q.all) & " " & boolean'image(p = q);
    deallocate(p);
    report "deallocated " & boolean'image(p = null);

    for i in a'range loop
      a(i) := new integer'(i * i);
    end loop;
    report "array " & integer'image(a(2).all);
    wait;
  end process;
end;
