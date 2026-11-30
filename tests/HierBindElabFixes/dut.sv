// Legal references that -elabuhdm reported as UH0725 (unresolved
// hierarchical reference); none may report anything:
//  * a class parameter / enum constant through a handle (`c.A`, `c.P`;
//    ivtest enum_in_class, sv_class_localparam);
//  * `q.pop_back` on a queue of a packed-array TYPEDEF, which elaborated as
//    an array_net (ivtest sv_queue_parray), and the bounded form `[$:2]`
//    (sv_queue_parray_bounded);
//  * a package task writing `s.v` of a package packed-struct variable,
//    which Surelog models as a net (ivtest sv_wildcard_import1);
//  * `item.index` inside an array method's `with` clause (sv-tests
//    unpacked-array-iterator-index-querying).
// The last module keeps an UNDEFINED element type on a queue an error
// (CP0317): the variable path must not swallow it.
package P;
  typedef struct packed { logic [15:0] v; } st;
  st s;
  task h(logic [15:0] i);
    s.v = s.v + i;
  endtask
endpackage

class C;
  typedef enum {A, B} e_t;
  localparam int P = 3;
  e_t e;
endclass

module top;
  import P::*;
  typedef reg [4:0] T1;
  typedef T1 [7:0] T2;
  T2 q_tst [$];
  T2 q_b [$:2];
  T2 elem;
  int arr[] = '{0, 1, 3, 3};
  int q[$];
  C c;
  int x;
  initial begin
    c = new;
    c.e = c.A;
    x = c.P;
    q_tst.push_back(1);
    elem = q_tst.pop_back;
    q_b = q_tst;
    q = arr.find with (item == item.index);
    h(1);
  end
endmodule

module undefined_elem;
  undefined_t uq [$];
endmodule
