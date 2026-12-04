// A formal of a class type keeps its default (`base accessor = null`): a
// call omitting it is legal (LRM 13.5.3).
class base; endclass
class R;
  extern static function void include_coverage(string scope, int models,
                                               base accessor = null);
  static function void g(string s, base b = null); endfunction
endclass
function void R::include_coverage(string scope, int models,
                                  base accessor = null);
endfunction
module top;
  initial begin
    R::include_coverage("*", 1);
    R::g("x");
  end
endmodule
