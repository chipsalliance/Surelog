// An `else begin if ... end` is a generate block of its own (LRM 27.5): it
// takes an implicit genblkN name and the nested if's block sits inside it.
// Only an `else if` with no begin/end shares the scope of its if-chain.
// Expected scopes (Yosys read_slang agrees; genblkN counts every generate
// construct of the module, LRM 27.6):
//   t.genblk1.mid  t.mid2  t.genblk3  t.genblk4.genblk1  t.genblk5.q
//   t.genblk6  t.genblk7.c  t.genblk8.d  t.genblk9[0..1]  t.genblk10.e
//   t.genblk11.f2  t.genblk12.genblk1.h  t.genblk13[0..1].r2
//   t.genblk14.r4[0..1]  t.lp[0].genblk1.r3  t.nm.genblk1.r5
//   t.genblk17  t.genblk17.r6  t.nb.r7  t.genblk19.r1  t.genblk20
//   t.genblk21.genblk1  t.y  t.genblk23  t.z  t.genblk25[0..1].genblk1
// (Verilator 5.032 differs on 22-24 only: genblk22.y, genblk23.genblk1,
// genblk24.z; slang follows LRM 27.5 there.)
module t;
  localparam int N = 4;
  // 1: else begin around an if (chipsalliance/Surelog#4961)
  if (N > 8) begin : big
    logic w;
  end else begin
    if (N > 2) begin : mid
      logic w;
    end
  end
  // 2: else if, no begin/end: the chain's scope
  if (N > 8) begin : big2
    logic w;
  end else if (N > 2) begin : mid2
    logic w;
  end
  // 3: unnamed if arm
  if (N > 2) begin
    logic w;
  end
  // 4: else begin around an unnamed if arm
  if (N > 8) begin
  end else begin
    if (N > 2) begin
      logic w;
    end
  end
  // 5: else begin with an item next to the if
  if (N > 8) begin
  end else begin
    logic a;
    if (N > 2) begin : q
      logic w;
    end
  end
  // 6: unnamed else-if arm: the chain's genblkN itself
  if (N > 8) begin
  end else if (N > 2) begin
    logic w;
  end
  // 7: case item begin around an if
  case (N)
    4: begin
      if (N > 2) begin : c
        logic w;
      end
    end
    default: ;
  endcase
  // 8: if arm begin around an if
  if (N > 2) begin
    if (N > 3) begin : d
      logic w;
    end
  end
  // 9: unnamed loop
  for (genvar i = 0; i < 2; i++) begin
    logic w;
  end
  // 10: else begin around a case
  if (N > 8) begin
  end else begin
    case (N)
      4: begin : e
        logic w;
      end
      default: ;
    endcase
  end
  // 11: else begin around an else-if chain
  if (N > 8) begin
  end else begin
    if (N > 6) begin : f1
      logic w;
    end else if (N > 2) begin : f2
      logic w;
    end
  end
  // 12: else begin inside else begin
  if (N > 8) begin
  end else begin
    if (N > 6) begin
    end else begin
      if (N > 2) begin : h
        logic w;
      end
    end
  end
  // 13: unnamed loop body around a named if
  for (genvar i = 0; i < 2; i++) begin
    if (N > 2) begin : r2
      logic w;
    end
  end
  // 14: else begin around a named loop
  if (N > 8) begin
  end else begin
    for (genvar i = 0; i < 2; i++) begin : r4
      logic w;
    end
  end
  // 15: else begin inside a named loop
  for (genvar i = 0; i < 1; i++) begin : lp
    if (N > 8) begin
    end else begin
      if (N > 2) begin : r3
        logic w;
      end
    end
  end
  // 16: else begin inside a named block
  if (N > 2) begin : nm
    if (N > 8) begin
    end else begin
      if (N > 2) begin : r5
        logic w;
      end
    end
  end
  // 17: unnamed arm at the end of an else-if chain, holding a named if
  if (N > 8) begin
  end else if (N > 6) begin
  end else if (N > 2) begin
    logic w;
    if (N > 3) begin : r6
      logic w;
    end
  end
  // 18: named else block: no genblk
  if (N > 8) begin
  end else begin : nb
    if (N > 2) begin : r7
      logic w;
    end
  end
  // 19: inside a generate region
  generate
    if (N > 8) begin
    end else begin
      if (N > 2) begin : r1
        logic w;
      end
    end
  endgenerate
  // 20: unnamed case item
  case (N)
    4: begin
      logic w;
    end
    default: ;
  endcase
  // 21: if arm begin around an unnamed if: genblk inside genblk
  if (N > 2) begin
    if (N > 3) begin
      logic w;
    end
  end
  // 22: if directly nested in an if arm, no begin/end: shares the scope
  if (N > 2)
    if (N > 3) begin : y
      logic w;
    end
  // 23: the same with an unnamed block: the outer construct's genblkN
  if (N > 2)
    if (N > 3) begin
      logic w;
    end
  // 24: if directly nested in a case item
  case (N)
    4: if (N > 3) begin : z
         logic w;
       end
    default: ;
  endcase
  // 25: unnamed loop body around an unnamed if
  for (genvar i = 0; i < 2; i++) begin
    if (N > 3) begin
      logic w;
    end
  end
endmodule
