// `cls::type_id::f()` from a class method: `type_id` is a typedef of the
// class, the call is checked against the type it names, not `cls`
// (UVM `b_seq::type_id::set_type_override(...)`).
class wrapper; endclass
class registry #(type T=int, string Tname="x") extends wrapper;
  static function void set_type_override(wrapper o); endfunction
endclass
class a_seq;
  typedef registry#(a_seq,"a_seq") type_id;
  static function type_id get_type(); return null; endfunction
endclass
class b_seq extends a_seq;
  typedef registry#(b_seq,"b_seq") type_id;
endclass
class test;
  function void build_phase();
    b_seq::type_id::set_type_override(a_seq::get_type());
  endfunction
endclass
module top; endmodule
