// UDP table entries (LRM 29.3.6): one symbol per input, and ONE output /
// current-state / next-state symbol.  The `bad_*` primitives each hold one
// error (ivtest br_gh1175a..e); `good_comb` and `good_seq` -- packed symbol
// runs (`01`), `?`, `-`, edges `(01)` / `r` / `*`, ANSI and non-ANSI
// headers -- must stay silent.
primitive good_comb(output o, input a, input b);
  table
    01 : 1;
    1? : 0;
    0 0 : 0;
  endtable
endprimitive

primitive good_seq(q, clk, d);
  output q; reg q;
  input clk, d;
  table
    (01) 0 : ? : 0;
    r 1 : ? : 1;
    (1?) ? : ? : -;
    * ? : ? : -;
    ? (??) : ? : -;
  endtable
endprimitive

primitive bad_inputs(output o, input a);
  table
    ? 1 ? 0 0 0 : 0;
  endtable
endprimitive

primitive bad_output(output o, input a);
  table
    0 : 0 0;
  endtable
endprimitive

primitive bad_current(output reg q, input a);
  table
    0 : 0 0 : 0;
  endtable
endprimitive

primitive bad_next(output reg q, input a);
  table
    0 : 0 : 0 0;
  endtable
endprimitive
