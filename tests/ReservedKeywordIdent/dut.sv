// Reserved keywords the grammar lets through as an identifier may not NAME
// a variable or net (LRM 5.6.2): `small` / `medium` / `large` are lexed as
// keywords only in their parenthesized charge-strength form, `incdir` only
// as `-incdir`, and `this` is an identifier alternative so that `this.x`
// parses.  Each declaration below must report PA0208 "Reserved keyword"
// (sv-tests keyword_small / _medium / _large / _incdir / _this); the
// legitimate uses (`this.x`, `trireg (small)`, `smallish`) must not.
class C;
  int x;
  function void set(int v); this.x = v; endfunction
endclass
module top();
  bit small;
  bit medium;
  logic large;
  wire incdir;
  bit this;
  trireg (small) t1;
  wire smallish;
endmodule
