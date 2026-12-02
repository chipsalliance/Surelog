// A class scope reached through a typedef of the class: `MyBaseT::T` with
// `typedef Base#(32) MyBaseT;` (LRM 6.6.7 nettype example, hdlconvertor
// std2017 p94 / std2012 p58).
class Base #(parameter p = 1);
  typedef struct {
    real r;
    bit [p-1:0] data;
  } T;
  static function T Tsum(input T driver[]);
    Tsum.r = 0.0;
    Tsum.data = 0;
  endfunction
endclass
typedef Base#(32) MyBaseT;
nettype MyBaseT::T narrowTsum with MyBaseT::Tsum;
typedef MyBaseT::T alias_t;
module top;
  narrowTsum net1;
  alias_t v;
endmodule
