// `this.a` names the class PROPERTY a, never the formal `a` of the method
// (issue #938); `this.b` an inherited one.
class base; int b; endclass
class foo extends base;
  int a;
  function void set(int a, int b);
    this.a = a;
    this.b = b;
  endfunction
endclass
