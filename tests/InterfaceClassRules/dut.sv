// LRM 8.26: interface classes are classes -- handles of them, at file,
// package and module scope, assignment from a class that implements one
// (directly or through an interface class it extends), and these errors:
//  * a method inherited with two prototypes (8.26.6.1, CP0379);
//  * a parameter / typedef inherited twice and not redeclared (8.26.6.2,
//    CP0380);
//  * `implements T` with T a type parameter (8.26.4, CP0381);
//  * an implemented interface class's typedef used unqualified (8.26.3,
//    CP0382);
//  * implementing an interface class before its definition (CP0383);
//  * constructing one (UH0749);
//  * assigning a class that does not implement it (UH0756).
package p;
  interface class PI; pure virtual function void f(); endclass
endpackage
interface class FI; pure virtual function void g(); endclass
interface class B #(type T = int); typedef T t_t; endclass
interface class D extends B#(int);
  pure virtual function void d(t_t x);  // inherited typedef: legal
endclass
interface class I1; pure virtual function void h(); endclass
interface class I2; pure virtual function int h(); endclass
class Conflict implements I1, I2;  // CP0379
  virtual function void h(); endfunction
endclass
interface class TwoT extends B#(int), B#(bit); endclass  // CP0380
class TP #(type T = FI) implements T; endclass  // CP0381
interface class TD; typedef int td_t; endclass
class UsesTd implements TD;
  td_t v;  // CP0382
endclass
typedef interface class Later;
class Early implements Later; endclass  // CP0383
interface class Later; endclass
class Impl implements FI, D;
  virtual function void g(); endfunction
  virtual function void d(int x); endfunction
endclass
class Other; endclass
module top;
  import p::*;
  PI pi;
  FI fi;
  B#(int) b;
  Impl impl;
  Other other;
  initial begin
    impl = new;
    other = new;
    fi = impl;    // legal: Impl implements FI
    b = impl;     // legal: through D extends B#(int)
    fi = other;   // UH0756
    fi = new;     // UH0749: an interface class cannot be constructed
  end
endmodule
