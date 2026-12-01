// IEEE 1800-2017 22.5.1: a `` paste can build a macro NAME, in a body and
// from pasted arguments, which are substituted as text; `\`" is an escaped
// quote in a `" string (ivtest sv_macro3b, attrib_expr).  An undefined
// macro passed as an argument is still reported (PP0102).
`define PREFIX_  my_prefix_
`define SUFFIX   my_suffix
`define name1    `PREFIX``_```SUFFIX
`define name2(p,s) p``_``s
`define stringify(text) `"text`"
`define ATTR(arg) (* attr = `"`\`"arg`\`"`" *)
module top;
  `ATTR(test) reg r;
  initial begin
    $display(`stringify(`name1));
    $display(`stringify(`name2(`PREFIX, `SUFFIX)));
    $display(`stringify(`NOT_DEFINED_MACRO));
  end
endmodule
