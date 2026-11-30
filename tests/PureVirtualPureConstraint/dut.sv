// A class that is not `virtual` may not declare a pure virtual method
// (LRM 8.21; sv-tests class_member_test_5) and must implement every pure
// constraint it inherits (LRM 18.5.2; sv-tests pure_constraint_2).  The
// `bad_*` classes hold the three errors; the rest is legal: pure members in
// a virtual class, a pure constraint implemented by the subclass or by a
// virtual intermediate, an abstract class that leaves it pure.
class bad_method;
  pure virtual task t1;
  pure virtual function int f2(int a);
endclass
virtual class with_pure;
  pure constraint pc;
endclass
class bad_constraint extends with_pure;
endclass
virtual class base;
  pure virtual function int f();
  pure constraint c;
endclass
class impl extends base;
  rand int x;
  virtual function int f(); return 1; endfunction
  constraint c { x > 0; }
endclass
virtual class mid extends base;
  constraint c { 1; }
endclass
class leaf extends mid;
  virtual function int f(); return 2; endfunction
endclass
virtual class still_abstract extends base;
endclass
