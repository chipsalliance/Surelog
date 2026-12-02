// Under -nobuiltin (as uhdm2rtlil read_sv runs Surelog): pre_randomize / post_randomize are built-in methods of every class
// (LRM 18.6.2), so an override may call the base version through `super`
// (LRM 18.6.2 example, hdlconvertor std2017 p506).
class XYPair;
  rand integer x, y;
endclass

class MyXYPair extends XYPair;
  function void pre_randomize();
    super.pre_randomize();
  endfunction
  function void post_randomize();
    super.post_randomize();
  endfunction
endclass

module top;
endmodule
