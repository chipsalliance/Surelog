// Translated from VHDL by Surelog -vhd2sv: tb.vhd

module tb (
);
  timeunit 1fs;
  timeprecision 1fs;
  logic vhd2sv_tick = 1'b0;
  localparam longint PERIOD = 64'sd10000000;
  localparam longint HALF = (PERIOD / 2);
  typedef enum logic [1:0] {Idle, Run, Done} state;
  typedef struct {
    longint at;
    real level;
  } sample;
  typedef sample samples [0:1];
  localparam sample ZERO = '{64'sd0, 0.0};
  typedef real unit_real;
  logic clk = 1'b0;
  state st = Idle;
  real level = 0.25;
  longint stamp = 64'sd0;
  longint dl;
  unit_real u = 0.0;
  samples log = '{default: ZERO};
  int ticks = 0;
  always begin
    clk <= #(HALF) (~clk);
    @(clk);
  end
  always begin
    if ((clk === 1'b1))
      begin
        ticks <= (ticks + 1);
      end
    @(clk);
  end
  longint t0 = longint'(64'h8000000000000000);
  longint t1 = longint'(64'h8000000000000000);
  real r = -1.7976931348623157e+308;
  int i = 7;
  int n = 0;
  sample s = '{at: longint'(64'h8000000000000000), level: -1.7976931348623157e+308};
  always begin
    $display("defaults %0d fs %.15g %0d fs %.15g", t0, r, dl, u);
    t0 = longint'($time);
    #(((HALF + (2 * 64'sd1000000)) - 64'sd1000));
    vhd2sv_tick <= !vhd2sv_tick;
    @(vhd2sv_tick);
    t1 = longint'($time);
    $display("elapsed %0d fs = %0d ps", (t1 - t0), ((t1 - t0) / 64'sd1000));
    r = ((real'(i) / 2.0) + 0.125);
    n = int'((r * 4.0));
    $display("r %.15g n %0d rounded 3 -3", r, n);
    $display("scaled %0d fs %0d fs %0d fs", longint'(real'(PERIOD) * 0.25), longint'(real'(64'sd3) * 0.5), (((t0 - t1) < 0) ? -(t0 - t1) : (t0 - t1)));
    level <= ((level * 3.0) - 1.0);
    stamp <= (longint'($time) + PERIOD);
    st <= Run;
    s = '{longint'($time), (0.1 + 0.2)};
    log[1] <= s;
    #(PERIOD);
    vhd2sv_tick <= !vhd2sv_tick;
    @(vhd2sv_tick);
    $display("level %.15g stamp %0d fs state %s clk '%b' ticks %0d", level, stamp, ((st == Idle) ? string'("idle") : (st == Run) ? string'("run") : string'("done")), clk, ticks);
    $display("sample %0d fs %.15g %s %s", log[1].at, log[1].level, ((log[0] === log[1]) ? string'("true") : string'("false")), ((level < 0.0) ? string'("true") : string'("false")));
    #(1us);
    vhd2sv_tick <= !vhd2sv_tick;
    @(vhd2sv_tick);
    st <= Done;
    #(0.5ns);
    vhd2sv_tick <= !vhd2sv_tick;
    @(vhd2sv_tick);
    $display("%s at %0d fs %s ticks %0d", ((st == Idle) ? string'("idle") : (st == Run) ? string'("run") : string'("done")), longint'($time), ((longint'($time) > 64'sd1000000000) ? string'("true") : string'("false")), ticks);
    $finish;
  end
endmodule
