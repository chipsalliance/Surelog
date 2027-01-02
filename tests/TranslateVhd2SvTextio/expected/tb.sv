// Translated from VHDL by Surelog -vhd2sv: tb.vhd

module tb (
);
  timeunit 1fs;
  timeprecision 1fs;
  function automatic string vhd2sv_upper(string s);
    return s.toupper();
  endfunction
  bit vhd2sv_ok;
  function automatic int vhd2sv_fopen(input string name, input string mode);
    int fd = $fopen(name, mode);
    if (fd == 0) $fatal(1, "cannot open file %s", name);
    return fd;
  endfunction
  function automatic void vhd2sv_readline(input int fd, inout string l);
    l = "";
    void'($fgets(l, fd));
    if (l.len() > 0 && l[l.len() - 1] == "\n") l = l.substr(0, l.len() - 2);
  endfunction
  function automatic bit vhd2sv_endfile(input int fd);
    int c = $fgetc(fd);
    if (c == -1) return 1'b1;
    void'($ungetc(c, fd));
    return 1'b0;
  endfunction
  function automatic string vhd2sv_justify(string s, bit right, int field);
    while (s.len() < field) s = right ? {" ", s} : {s, " "};
    return s;
  endfunction
  function automatic string vhd2sv_time(longint v, longint u, string un);
    longint q = v / u;
    longint r = v % u;
    int k = 0;
    string f;
    if (r == 0) return $sformatf("%0d %s", q, un);
    for (longint t = u; t > 1; t = t / 10) k++;
    f = $sformatf("%0d", r < 0 ? -r : r);
    while (f.len() < k) f = {"0", f};
    while (f[f.len() - 1] == "0") f = f.substr(0, f.len() - 2);
    return $sformatf("%s%0d.%s %s", v < 0 && q == 0 ? string'("-") : string'(""), q, f, un);
  endfunction
  function automatic void vhd2sv_skip(inout string l);
    int k = 0;
    while (k < l.len() && (l[k] == " " || l[k] == "\t" || l[k] == 8'ha0)) k++;
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_int(inout string l, inout int v, output bit ok);
    int k = 0;
    longint n = 0;
    bit neg = 1'b0;
    vhd2sv_skip(l);
    ok = 1'b0;
    if (k < l.len() && (l[k] == "-" || l[k] == "+")) begin
      neg = l[k] == "-";
      k++;
    end
    while (k < l.len() && ((l[k] >= "0" && l[k] <= "9") || (ok && l[k] == "_"))) begin
      if (l[k] != "_") n = n * 10 + (l[k] - "0");
      ok = 1'b1;
      k++;
    end
    if (!ok) return;
    v = int'(neg ? -n : n);
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic logic vhd2sv_bit(byte c, bit sl, output bit ok);
    ok = 1'b1;
    if (c == "0" || (sl && c == "L")) return 1'b0;
    if (c == "1" || (sl && c == "H")) return 1'b1;
    if (sl && c == "Z") return 1'bz;
    if (sl && (c == "U" || c == "X" || c == "W" || c == "-")) return 1'bx;
    ok = 1'b0;
    return 1'b0;
  endfunction
  function automatic logic [4095:0] vhd2sv_read_bits(inout string l, input int n, input logic [4095:0] v, input bit sl, output bit ok);
    logic [4095:0] r = '0;
    int k = 0;
    int got = 0;
    bit one;
    logic b;
    vhd2sv_skip(l);
    while (got < n && k < l.len()) begin
      if (got > 0 && l[k] == "_") begin
        k++;
        continue;
      end
      b = vhd2sv_bit(l[k], sl, one);
      if (!one) break;
      r = {r[4094:0], b};
      got++;
      k++;
    end
    ok = got == n;
    if (!ok) return v;
    l = l.substr(k, l.len() - 1);
    return r;
  endfunction
  function automatic void vhd2sv_read_bool(inout string l, inout bit v, output bit ok);
    string w;
    int k = 0;
    vhd2sv_skip(l);
    while (k < l.len() && l[k] != " " && l[k] != "\t") k++;
    w = l.substr(0, k - 1);
    ok = w.tolower() == "true" || w.tolower() == "false";
    if (!ok) return;
    v = w.tolower() == "true";
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_real(inout string l, inout real v, output bit ok);
    string w;
    int k = 0;
    vhd2sv_skip(l);
    while (k < l.len() && ((l[k] >= "0" && l[k] <= "9") || l[k] == "." || l[k] == "-" ||
                           l[k] == "+" || l[k] == "e" || l[k] == "E")) k++;
    w = l.substr(0, k - 1);
    ok = k > 0 && $sscanf(w, "%f", v) == 1;
    if (ok) l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_sread(inout string l, input int n, inout string v, output int len);
    int k = 0;
    vhd2sv_skip(l);
    while (k < n && k < l.len() && l[k] != " " && l[k] != "\t") k++;
    len = k;
    v = k == 0 ? v : v.len() > k ? {l.substr(0, k - 1), v.substr(k, v.len() - 1)} : l.substr(0, k - 1);
    l = l.substr(k, l.len() - 1);
  endfunction
  function automatic void vhd2sv_read_str(inout string l, input int n, inout string v, output bit ok);
    ok = l.len() >= n;
    if (!ok) return;
    v = l.substr(0, n - 1);
    l = l.substr(n, l.len() - 1);
  endfunction
  typedef enum logic {Idle, Run} state;
  int fo = vhd2sv_fopen(string'("tb_out.txt"), "w");
  int fi;
  string l;
  int i = -2147483648;
  int j = -2147483648;
  int n = -2147483648;
  logic b = 1'b0;
  logic [3:0] v = '0;
  logic [3:0] sl;
  logic ok = 1'b0;
  logic bo = 1'b0;
  string s;
  real r = -1.7976931348623157e+308;
  always begin
    l = {l, string'("int ")};
    l = {l, $sformatf("%0d", 42)};
    l = {l, string'(" ")};
    l = {l, vhd2sv_justify($sformatf("%0d", (-7)), 1'b1, 5)};
    l = {l, string'("|")};
    l = {l, vhd2sv_justify($sformatf("%0d", 12), 1'b0, 5)};
    l = {l, string'("|")};
    $write("%s\n", l);
    l = "";
    l = {l, (1'b1 ? string'("true") : string'("false"))};
    l = {l, string'(" ")};
    l = {l, $sformatf("%b", 1'b1)};
    l = {l, string'(" ")};
    l = {l, $sformatf("%b", 4'b1010)};
    l = {l, string'(" ")};
    l = {l, vhd2sv_upper($sformatf("%b", 4'b01xz))};
    l = {l, string'(" ")};
    l = {l, vhd2sv_upper($sformatf("%h", 8'b10101111))};
    l = {l, string'(" ")};
    l = {l, string'("run")};
    $write("%s\n", l);
    l = "";
    l = {l, $sformatf("%e", 1.5)};
    l = {l, string'(" ")};
    l = {l, $sformatf("%.2f", 3.14159)};
    l = {l, string'(" ")};
    l = {l, vhd2sv_time(64'sd10000000, 64'sd1000000, "ns")};
    l = {l, string'(" ")};
    l = {l, vhd2sv_time(64'sd1500000, 64'sd1000000, "ns")};
    l = {l, string'(" ")};
    l = {l, vhd2sv_time(64'sd40000000, 64'sd1000, "ps")};
    l = {l, string'(" ")};
    l = {l, vhd2sv_justify($sformatf("%0d", 123), 1'b1, 6)};
    $write("%s\n", l);
    l = "";
    l = {l, string'("to the file")};
    $fwrite(fo, "%s\n", l);
    l = "";
    $fwrite(fo, "%s", string'("no new line"));
    $fclose(fo);
    l = string'("abc");
    $display("new %s %0d", l, int'(l.len()));
    l = "";
    $display("null %s", ((l == string'("")) ? string'("true") : string'("false")));
    fi = vhd2sv_fopen(string'("data.txt"), "r");
    vhd2sv_readline(fi, l);
    vhd2sv_read_int(l, i, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    vhd2sv_read_int(l, j, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    b = vhd2sv_read_bits(l, 1, b, 1'b0, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    v = vhd2sv_read_bits(l, 4, v, 1'b0, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    vhd2sv_read_bool(l, bo, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    vhd2sv_read_str(l, 4, s, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    vhd2sv_read_real(l, r, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    $display("%0d %0d '%b' %b %s [%s] %.15g", i, j, b, v, (bo ? string'("true") : string'("false")), s, r);
    vhd2sv_read_int(l, i, ok);
    $display("after %s %0d", (ok ? string'("true") : string'("false")), int'(l.len()));
    vhd2sv_readline(fi, l);
    sl = vhd2sv_read_bits(l, 4, sl, 1'b1, vhd2sv_ok);
    if (!vhd2sv_ok) $error("read failed");
    $display("sl %s rest [%s]", vhd2sv_upper($sformatf("%b", sl)), l);
    n = 0;
    while ((!vhd2sv_endfile(fi)))
      begin
        vhd2sv_readline(fi, l);
        n = (n + 1);
        $display("line %0d %0d", n, int'(l.len()));
      end
    $fclose(fi);
    wait (1'b0);
  end
endmodule
