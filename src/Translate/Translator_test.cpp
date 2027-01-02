/*
 Copyright 2026 Alain Dargelas

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

 http://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
 */

// -vhd2sv / -sv2vhd, run with the surelog executable.
//
// tests/TranslateVhd2Sv is a mixed project: VHDL units in two directories,
// one file holding two units, a SystemVerilog file already in the target
// language, and a unit the translator refuses by name (rtl/gen.vhd, a
// generate statement).  Its expected/ directory is what `-vhd2sv -o <dir>`
// writes for these sources.  The files were written by the translator, not
// by hand, and checked with
//   scripts/translate_check.py vhdl core rtl/types_pkg.vhd ip/leaf.vhd
//   rtl/core.vhd
// which ran these checks:
//   * Surelog parses and elaborates the translation.
//   * Verilator 5.054 --lint-only accepts it.
//   * A yosys + uhdm2rtlil miter of the VHDL and the SystemVerilog `core`
//     (12 cycles from an all-zero state) is proven.
//   * nvc 1.23.1 --std=2019 and Verilator agree on every output over 96
//     random cycles in which every input bit toggles.
// Regenerate them the same way when the translation changes, and check
// them again.

#include <gtest/gtest.h>

#include <algorithm>
#include <atomic>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <system_error>
#include <vector>

namespace fs = std::filesystem;

namespace {

std::string readFile(const fs::path& p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream s;
  s << in.rdbuf();
  // The same text on every OS: a checkout may give the expected files CRLF.
  std::string t = s.str();
  t.erase(std::remove(t.begin(), t.end(), '\r'), t.end());
  return t;
}

// Paths in a log with '/' separators, as on every OS.
std::string generic(std::string s) {
  std::replace(s.begin(), s.end(), '\\', '/');
  return s;
}

fs::path project() {
  return fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2Sv";
}

// A fresh directory for one test.
fs::path scratch() {
  static std::atomic<int> counter{0};
  const auto* info = testing::UnitTest::GetInstance()->current_test_info();
  fs::path d = fs::path(testing::TempDir()) /
               (std::string("Translator-") + info->name() + "-" +
                std::to_string(counter++));
  std::error_code ec;
  fs::remove_all(d, ec);
  fs::create_directories(d);
  return fs::canonical(d);
}

// Runs surelog in `cwd`, a scratch directory (without -o, Surelog writes
// slpp_all/ there); appends its output to `log`.  The tests check the
// output, not the exit status.
void run(const fs::path& cwd, const std::string& args, std::string& log) {
  const fs::path out = cwd / "step.log";
#if defined(_WIN32)
  // The scratch directory may be on another drive than the build.
  const std::string cd = "cd /d \"";
#else
  const std::string cd = "cd \"";
#endif
  const std::string cmd = cd + cwd.string() + "\" && \"" + SURELOG_BINARY +
                          "\" -nocache -nobuiltin " + args + " > \"" +
                          out.string() + "\" 2>&1";
  const int rc = std::system(cmd.c_str());
  log += "exit status " + std::to_string(rc != 0) + "\n";
  log += readFile(out);
}

const std::vector<std::string> kSources = {"rtl/types_pkg.vhd", "ip/leaf.vhd",
                                           "rtl/core.vhd", "rtl/gen.vhd",
                                           "util/parity.sv"};

// A source path, absolute: the runs are not in the project's directory.
std::string src(const std::string& f) {
  return " \"" + (project() / f).string() + "\"";
}

std::string sources() {
  std::string s;
  for (const std::string& f : kSources) s += src(f);
  return s;
}

}  // namespace

// The output tree mirrors the sources: one file per source, the extension
// changed for a translated one, the SystemVerilog file copied as it is, the
// refused unit's file not written, and translated.f in the source order.
TEST(Translator, Vhd2SvProject) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  std::string log;
  run(d, "-parse -vhd2sv -o \"" + out.string() + "\"" + sources(), log);
  log = generic(log);
  EXPECT_NE(log.find("rtl/gen.vhd:13:6: Cannot translate into the target "
                     "language: generate statement"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("Translated file not written: " +
                     (out / "rtl" / "gen.sv").generic_string()),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(out / "rtl" / "gen.sv"));
  for (const char* f : {"rtl/types_pkg.sv", "ip/leaf.sv", "rtl/core.sv",
                        "util/parity.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(project() / "expected" / f));
  }
  EXPECT_EQ(readFile(out / "util" / "parity.sv"),
            readFile(project() / "util" / "parity.sv"));
}

// A process that runs once (`wait;`) is the model's initial: an initial
// block.
TEST(Translator, RunOnceProcess) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "once.vhd", std::ios::binary);
    f << "library ieee;\nuse ieee.std_logic_1164.all;\n"
         "entity once is\n  port (clk : in std_logic; q : out std_logic);\n"
         "end once;\narchitecture a of once is\nbegin\n"
         "  process is\n  begin\n    q <= '0';\n    wait;\n  end process;\n"
         "end a;\n";
  }
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + (d / "out").string() + "\" \"" +
          (d / "once.vhd").string() + "\"",
      log);
  log = generic(log);
  ASSERT_TRUE(fs::exists(d / "out" / "once.sv")) << log;
  EXPECT_NE(readFile(d / "out" / "once.sv")
                .find("  initial begin\n    q <= 1'b0;\n  end\n"),
            std::string::npos)
      << log;
}

// An integer output port that a process writes starts at T'left: nothing
// for NATURAL, 1 for POSITIVE (STD.STANDARD holds them without a range).
TEST(Translator, StandardSubtypeLeft) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "nat.vhd", std::ios::binary);
    f << "library ieee;\nuse ieee.std_logic_1164.all;\n"
         "entity nat is\n  port (clk : in std_logic; a : in natural;\n"
         "    n : out natural; p : out positive);\nend nat;\n"
         "architecture a of nat is\nbegin\n"
         "  process (clk) begin\n    if rising_edge(clk) then\n"
         "      n <= a; p <= a + 1;\n    end if;\n  end process;\nend a;\n";
  }
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + (d / "out").string() + "\" \"" +
          (d / "nat.vhd").string() + "\"",
      log);
  const std::string sv = readFile(d / "out" / "nat.sv");
  EXPECT_NE(sv.find("output int n,"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("output int p = 1"), std::string::npos) << sv << log;
}

namespace {

// Translates the VHDL `text` (file `name` of a scratch directory, with the
// extra surelog arguments `args`); returns the log, and the translation in
// `sv` ("" when it is not written).
std::string vhd2sv(const fs::path& d, const std::string& name,
                   const std::string& text, std::string& sv,
                   const std::string& args = "") {
  {
    std::ofstream f(d / name, std::ios::binary);
    f << text;
  }
  std::string log;
  run(d,
      "-parse -vhd2sv " + args + " -o \"" + (d / "out").string() + "\" \"" +
          (d / name).string() + "\"",
      log);
  fs::path out = d / "out" / name;
  out.replace_extension(".sv");
  sv = fs::exists(out) ? readFile(out) : "";
  return generic(log);
}

}  // namespace

// A variable of a combinational process: one never written is set to its
// initial value at each run (a static initializer runs once), one written
// before it is read takes none, and one that keeps its value from one run
// to the next is refused (tools read an always_comb as logic).
TEST(Translator, CombinationalProcessVariables) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "pv.vhd",
      "library ieee;\nuse ieee.std_logic_1164.all;\n"
      "use ieee.numeric_std.all;\n"
      "entity pv is\n  port (a : in unsigned(7 downto 0);\n"
      "    d : out std_logic_vector(3 downto 0); e : out unsigned(7 downto "
      "0));\nend entity;\n"
      "architecture rtl of pv is\nbegin\n"
      "  p1 : process (all)\n    variable n : integer := 2;\n"
      "    variable u : unsigned(7 downto 0) := to_unsigned(100, 8);\n"
      "  begin\n    d <= \"0000\";\n    d(n) <= '1';\n"
      "    u := a / 3;\n    e <= u;\n  end process;\nend architecture;\n",
      sv);
  EXPECT_NE(sv.find("    int n;\n    logic [7:0] u;\n    n = 2;\n"),
            std::string::npos)
      << sv << log;
  log = vhd2sv(d, "st.vhd",
               "library ieee;\nuse ieee.std_logic_1164.all;\n"
               "use ieee.numeric_std.all;\n"
               "entity st is\n  port (a : in unsigned(7 downto 0);\n"
               "    e : out unsigned(7 downto 0));\nend entity;\n"
               "architecture rtl of st is\nbegin\n"
               "  process (all)\n"
               "    variable u : unsigned(7 downto 0) := to_unsigned(100, "
               "8);\n  begin\n    u := u xor a;\n    e <= u;\n"
               "  end process;\nend architecture;\n",
               sv);
  EXPECT_NE(log.find("st.vhd:11:14: Cannot translate into the target "
                     "language: variable u of a combinational process that "
                     "keeps its value from one run to the next"),
            std::string::npos)
      << log;
  EXPECT_EQ(sv, "");
}

// An object declared without an initial value starts at T'left: the left
// bound of a ranged integer, '0' for BIT, the first literal of an
// enumeration, each element's of a record.
TEST(Translator, ImplicitLeftInitialValue) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "lf.vhd",
             "entity lf is\n  port (o1, o2, o3 : out integer; o4 : out bit);\n"
             "end entity;\narchitecture rtl of lf is\n"
             "  type two is range 1 to 2;\n  type rec is record x1 : two; end "
             "record;\n  type st is (s0, s1);\n"
             "  signal c : integer range 3 to 9;\n"
             "  signal d : integer range 9 downto 3;\n  signal b : bit;\n"
             "  signal s : st;\nbegin\n  o1 <= c;\n  o2 <= d;\n"
             "  o4 <= b when s = s0 else '1';\n"
             "  p : process (all)\n    variable r : rec;\n  begin\n"
             "    o3 <= integer(r.x1);\n  end process;\nend architecture;\n",
             sv);
  for (const char* s : {"logic [3:0] c = 3;", "logic [3:0] d = 9;",
                        "logic b = 1'b0;", "st s = s0;", "r = '{x1: 1};"}) {
    SCOPED_TRACE(s);
    EXPECT_NE(sv.find(s), std::string::npos) << sv << log;
  }
}

// A slice of a signed vector is signed: resize extends its sign bit.
TEST(Translator, SignedSlice) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "ss.vhd",
             "library ieee;\nuse ieee.std_logic_1164.all;\n"
             "use ieee.numeric_std.all;\n"
             "entity ss is\n  port (t : in signed(4 downto 0); y : out "
             "signed(7 downto 0));\nend entity;\n"
             "architecture rtl of ss is\nbegin\n"
             "  y <= resize(t(3 downto 0), 8);\nend architecture;\n",
             sv);
  EXPECT_NE(sv.find("assign y = $signed(8'($signed(t[3:0])));"),
            std::string::npos)
      << sv << log;
}

// A constant of an enumeration type (folded to its position) is written as
// its literal.  `use work.q.st` makes st visible, not q's constant sel that
// a signal is named as: the type and its literals are imported.
TEST(Translator, EnumerationConstant) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "ec.vhd",
             "package q is\n  type st is (a0, a1, a2);\n"
             "  constant sel : st := a2;\nend package q;\n"
             "use work.q.st;\nentity ec is\n  port (s : in bit; h : out "
             "bit);\nend entity;\narchitecture a of ec is\n"
             "  signal sel : st;\nbegin\n"
             "  sel <= work.q.a1 when s = '1' else work.q.a0;\n"
             "  h <= '1' when sel = work.q.a2 else '0';\nend architecture;\n",
             sv);
  EXPECT_NE(sv.find("localparam st sel = a2;"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("  import q::st;\n  import q::a0;\n  import q::a1;\n"
                    "  import q::a2;\n"),
            std::string::npos)
      << sv << log;
}

// A string literal compared with a signed operand is signed.
TEST(Translator, SignedLiteralCompare) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "sl.vhd",
             "library ieee;\nuse ieee.std_logic_1164.all;\n"
             "use ieee.numeric_std.all;\n"
             "entity sl is\n  port (v : in signed(2 downto 0); le, lt : out "
             "boolean);\nend entity;\narchitecture rtl of sl is\nbegin\n"
             "  le <= v <= \"010\";\n  lt <= \"101\" < v;\n"
             "end architecture;\n",
             sv);
  EXPECT_NE(sv.find("assign le = (v <= $signed(3'b010));"), std::string::npos)
      << sv << log;
  EXPECT_NE(sv.find("assign lt = ($signed(3'b101) < v);"), std::string::npos)
      << sv << log;
}

// A type of a package named by an expanded name, without a use clause:
// pkg::t.
TEST(Translator, ExpandedNameType) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "en.vhd",
             "package defs is\n  type st is (s0, s1);\nend package;\n"
             "entity en is\n  port (o : out work.defs.st);\nend entity;\n"
             "architecture a of en is\nbegin\n  o <= work.defs.s1;\n"
             "end architecture;\n",
             sv);
  EXPECT_NE(sv.find("output defs::st o"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("assign o = defs::s1;"), std::string::npos) << sv << log;
}

// Constructs the translation does not have, refused by name.
TEST(Translator, Vhd2SvNamedRefusals) {
  struct Case {
    const char* file;
    const char* text;
    const char* error;
  };
  const Case cases[] = {
      // A variable of a process named as a type of the architecture:
      // SystemVerilog has one name space of a module's types and objects.
      {"vt.vhd",
       "entity vt is\nend;\narchitecture t of vt is\n"
       "  type x is (a, b);\nbegin\n  process\n"
       "    variable x : integer;\n  begin\n    wait;\n  end process;\n"
       "end;\n",
       "vt.vhd:7:14: Cannot translate into the target language: variable x "
       "named as a type of the unit"},
      // An access type of an unconstrained array.
      {"au.vhd",
       "entity au is\nend;\narchitecture t of au is\nbegin\n  process\n"
       "    type bvp is access bit_vector;\n    variable p : bvp;\n"
       "  begin\n    wait;\n  end process;\nend;\n",
       "au.vhd:6:5: Cannot translate into the target language: access type "
       "of an unconstrained array (not translated yet)"},
      // An access value assigned to a record: r := p.all, in VHDL.
      {"ar.vhd",
       "entity ar is\nend;\narchitecture t of ar is\nbegin\n  process\n"
       "    type rec is record\n      x : integer;\n    end record;\n"
       "    type rp is access rec;\n    variable p : rp;\n"
       "    variable r : rec;\n  begin\n    r := p;\n    wait;\n"
       "  end process;\nend;\n",
       "ar.vhd:13:10: Cannot translate into the target language: value of an "
       "access type where one of another type is wanted, or the reverse"},
      // A file of integers: SystemVerilog reads and writes no typed file.
      {"fi.vhd",
       "entity fi is\nend;\narchitecture t of fi is\n"
       "  type ifile is file of integer;\nbegin\n  process\n"
       "    file f : ifile;\n  begin\n    wait;\n  end process;\nend;\n",
       "fi.vhd:4:3: Cannot translate into the target language: type "
       "declaration of class file_typespec"},
      // A slice of a string as a target: substr() is no lvalue.
      {"sx.vhd",
       "entity sx is\nend;\narchitecture t of sx is\nbegin\n  process\n"
       "    variable s : string(1 to 6) := \"abcdef\";\n  begin\n"
       "    s(1 to 3) := \"foo\";\n    wait;\n  end process;\nend;\n",
       "sx.vhd:8:5: Cannot translate into the target language: assignment "
       "to a slice of a string (not translated yet)"},
      // FILE_OPEN's status of the open.
      {"fs.vhd",
       "use std.textio.all;\nentity fs is\nend;\narchitecture t of fs is\n"
       "begin\n  process\n    file f : text;\n"
       "    variable st : file_open_status;\n  begin\n"
       "    file_open(st, f, \"x.txt\", read_mode);\n    wait;\n"
       "  end process;\nend;\n",
       "fs.vhd:8:14: Cannot translate into the target language: object of "
       "type file_open_status"},
      // The range of a for loop is evaluated once, on entry.
      {"fr.vhd",
       "entity fr is\n  port (y : out integer);\nend entity;\n"
       "architecture rtl of fr is\nbegin\n  process (all)\n"
       "    variable n, acc : integer;\n  begin\n    n := 5;\n    acc := 0;\n"
       "    for i in 1 to n loop\n      n := 3;\n      acc := acc + 1;\n"
       "    end loop;\n    y <= acc;\n  end process;\nend architecture;\n",
       "fr.vhd:11:5: Cannot translate into the target language: loop whose "
       "body writes n, a variable of its range"},
      // A null slice of a BIT_VECTOR.
      {"ns.vhd",
       "entity ns is\n  port (x : in bit_vector(0 to 7); s : out integer);\n"
       "end entity;\narchitecture rtl of ns is\nbegin\n"
       "  s <= x(5 to 2)'length;\nend architecture;\n",
       "ns.vhd:6:8: Cannot translate into the target language: null slice"},
      // A wait for a time that is not static: at 0 it would be a delta
      // cycle.
      {"wv.vhd",
       "entity wv is\nend;\narchitecture t of wv is\nbegin\n  process\n"
       "    variable d : time := 5 ns;\n  begin\n    wait for d;\n"
       "    wait;\n  end process;\nend;\n",
       "wv.vhd:8:14: Cannot translate into the target language: delay that "
       "is not static"},
      // An object of a subtype of TIME of no initial value: the model keeps
      // no range of it, so its left bound is not known.
      {"ts.vhd",
       "entity ts is\nend;\narchitecture t of ts is\n"
       "  subtype short is time range 1 ns to 10 ns;\n"
       "  signal s : short;\nbegin\nend;\n",
       "ts.vhd:5:10: Cannot translate into the target language: object of "
       "a subtype of time, of no initial value"},
      // A delay of a generic that an instance sets to 0 ns: a delta cycle
      // there.
      {"tg.vhd",
       "entity tgc is\n  generic (P : time := 10 ns);\n  port (c : out bit);\n"
       "end;\narchitecture t of tgc is\n  signal s : bit := '0';\nbegin\n"
       "  s <= not s after P;\n  c <= s;\nend;\n"
       "entity tg is\nend;\narchitecture t of tg is\n  signal a : bit;\n"
       "begin\n  u : entity work.tgc generic map (P => 0 ns) port map (c => "
       "a);\n"
       "end;\n",
       "tg.vhd:8:20: Cannot translate into the target language: delay of a "
       "generic that instance work@tg.u makes 0 or negative"},
      // A postponed process: after the last delta of its time step.
      {"pp.vhd",
       "entity pp is\n  port (clk, q : in bit);\nend;\n"
       "architecture t of pp is\nbegin\n"
       "  postponed process (clk)\n  begin\n"
       "    assert q = '1';\n  end process;\nend;\n",
       "pp.vhd:6:3: Cannot translate into the target language: postponed "
       "process"},
      // A delay in a process that runs again: an inertial delay may delete
      // a transaction a later assignment supersedes.
      {"da.vhd",
       "entity da is\n  port (clk, d : in bit; q : out bit);\nend;\n"
       "architecture t of da is\nbegin\n  process\n  begin\n"
       "    wait until clk = '1';\n    q <= d after 2 ns;\n"
       "  end process;\nend;\n",
       "da.vhd:9:5: Cannot translate into the target language: signal "
       "assignment with a delay in a process that runs again"},
      // A signal a run-once process assigns twice.
      {"dt.vhd",
       "entity dt is\nend;\narchitecture t of dt is\n"
       "  signal s : bit;\nbegin\n  process\n  begin\n"
       "    s <= '1';\n    s <= '0' after 2 ns;\n    wait;\n"
       "  end process;\nend;\n",
       "dt.vhd:9:5: Cannot translate into the target language: signal "
       "assignment with a delay to a signal the process assigns again"},
      // A delay in a loop.
      {"dl.vhd",
       "entity dl is\nend;\narchitecture t of dl is\n"
       "  signal s : bit;\nbegin\n  process\n  begin\n"
       "    for i in 1 to 3 loop\n      s <= '1' after 2 ns;\n"
       "    end loop;\n    wait;\n  end process;\nend;\n",
       "dl.vhd:9:7: Cannot translate into the target language: signal "
       "assignment with a delay in a loop"},
      // A delay in a process of a sensitivity list.
      {"ds.vhd",
       "entity ds is\n  port (a : in bit; y : out bit);\nend;\n"
       "architecture t of ds is\nbegin\n  process (a)\n  begin\n"
       "    y <= a after 1 ns;\n  end process;\nend;\n",
       "ds.vhd:8:5: Cannot translate into the target language: signal "
       "assignment with a delay in a process of a sensitivity list"},
      // A concurrent delay of another signal's value.
      {"dc.vhd",
       "entity dc is\n  port (a : in bit; y : out bit);\nend;\n"
       "architecture t of dc is\nbegin\n  y <= a after 1 ns;\nend;\n",
       "dc.vhd:6:3: Cannot translate into the target language: concurrent "
       "signal assignment with a delay, of a value other than one of its "
       "own target"},
      // A concurrent transport delay: the process of LRM 11.6 of a
      // sensitivity list.
      {"dp.vhd",
       "entity dp is\n  port (a : in bit; y : out bit);\nend;\n"
       "architecture t of dp is\nbegin\n"
       "  y <= transport a after 1 ns;\nend;\n",
       "Cannot translate into the target language: signal assignment with a "
       "delay in a process of a sensitivity list"},
      // The declarations of a VHDL-2019 sequential block.
      {"sb.vhd",
       "entity sb is\n  port (d : in integer; y : out integer);\nend entity;\n"
       "architecture a of sb is\nbegin\n  process (d) is\n"
       "  begin\n    blk: block is\n      constant c : integer := d + 1;\n"
       "    begin\n      y <= c;\n    end block blk;\n  end process;\n"
       "end architecture;\n",
       "sb.vhd:8:10: Cannot translate into the target language: "
       "declarations in a nested block"},
      // The ordering of arrays that are not vectors is lexicographic.
      {"ao.vhd",
       "entity ao is\n  port (a, b : in integer; lt : out boolean);\n"
       "end entity;\narchitecture rtl of ao is\n"
       "  signal v : integer_vector(1 to 2);\nbegin\n  v <= (b, a);\n"
       "  lt <= integer_vector'(a, b) < v;\nend architecture;\n",
       "ao.vhd:8:9: Cannot translate into the target language: ordering of "
       "arrays that are not vectors"},
      // SystemVerilog has no empty structure.
      {"er.vhd",
       "entity er is\nend er;\narchitecture arch of er is\n"
       "  type t is record\n  end record;\nbegin\nend arch;\n",
       "er.vhd:4:3: Cannot translate into the target language: record of no "
       "element"},
      // A constant of a signal's (initial) value is no SystemVerilog
      // constant.
      {"cs.vhd",
       "entity cs is\nend entity;\narchitecture a0 of cs is\n"
       "  signal s : bit_vector(3 downto 0) := x\"a\";\n"
       "  constant c : bit_vector(3 downto 0) := s;\nbegin\n"
       "end architecture;\n",
       "cs.vhd:5:12: Cannot translate into the target language: constant c "
       "whose value reads the signal or variable s"},
      // A BIT_VECTOR port of no range takes its length from the actual.
      {"uc.vhd",
       "entity uc is\n  port (d : in bit_vector; q : out bit_vector);\n"
       "end entity;\narchitecture rtl of uc is\nbegin\n  q <= d;\n"
       "end architecture;\n",
       "uc.vhd:2:9: Cannot translate into the target language: object of "
       "an unconstrained array type"},
      // SystemVerilog has no empty vector.
      {"nr.vhd",
       "entity nr is\n  port (z : out bit);\nend entity;\n"
       "architecture rtl of nr is\n  signal s : bit_vector(3 to 2);\n"
       "begin\n  z <= '1';\nend architecture;\n",
       "nr.vhd:5:25: Cannot translate into the target language: null range"},
      {"ng.vhd",
       "entity ng is\n  generic (W : natural := 0);\n"
       "  port (d : in bit_vector(W - 1 downto 0); z : out bit);\n"
       "end entity;\narchitecture rtl of ng is\nbegin\n  z <= '1';\n"
       "end architecture;\n",
       "ng.vhd:3:27: Cannot translate into the target language: null range "
       "with the default values of its generics"},
      // A deferred constant whose package body is not in the design.
      {"dc.vhd", "package dc is\n  constant c1 : integer;\nend package;\n",
       "dc.vhd:2:12: Cannot translate into the target language: deferred "
       "constant c1 whose value is not known"},
      // A process of no wait statement and no sensitivity list runs for
      // ever at time 0.
      {"nw.vhd",
       "entity nw is\nend;\narchitecture t of nw is\nbegin\n  process\n"
       "    variable k : integer := 0;\n  begin\n    k := k + 1;\n"
       "  end process;\nend;\n",
       "nw.vhd:5:3: Cannot translate into the target language: process "
       "without a sensitivity list or a wait statement"},
      // wait until .. for ..: a timeout and a condition.
      {"wt.vhd",
       "entity wt is\nend;\narchitecture t of wt is\n"
       "  signal a : bit := '0';\nbegin\n  process\n  begin\n"
       "    wait until a = '1' for 4 ns;\n    wait;\n  end process;\nend;\n",
       "wt.vhd:8:5: Cannot translate into the target language: wait with a "
       "timeout and a condition or a sensitivity list"},
      // A delta cycle: SystemVerilog's regions do not count them.
      {"wz.vhd",
       "entity wz is\nend;\narchitecture t of wz is\n"
       "  signal a : bit := '0';\nbegin\n  process\n  begin\n"
       "    a <= '1';\n    wait for 0 ns;\n    wait;\n  end process;\nend;\n",
       "wz.vhd:9:5: Cannot translate into the target language: wait for 0 ns"},
      // exit of an outer loop.
      {"nl.vhd",
       "entity nl is\nend;\narchitecture t of nl is\nbegin\n  process\n"
       "  begin\n    outer: for i in 0 to 3 loop\n"
       "      for j in 0 to 3 loop\n        exit outer when j = i;\n"
       "      end loop;\n    end loop;\n    wait;\n  end process;\nend;\n",
       "nl.vhd:9:9: Cannot translate into the target language: exit of a "
       "named loop"},
      // A return of a process (VHDL allows it in a subprogram only).
      {"rp.vhd",
       "entity rp is\nend;\narchitecture t of rp is\nbegin\n  process\n"
       "  begin\n    wait for 1 ns;\n    return;\n  end process;\nend;\n",
       "rp.vhd:8:5: Cannot translate into the target language: return "
       "statement outside a subprogram"},
      // A slice actual of an unconstrained formal: the model holds no type
      // of the slice's range, that the specialization would take.
      {"ua.vhd",
       "entity ua is\nend;\narchitecture t of ua is\n"
       "  signal a : bit_vector(7 downto 0);\n"
       "  function n(x : bit_vector) return integer is\n  begin\n"
       "    return x'length;\n  end;\nbegin\n  process\n  begin\n"
       "    report integer'image(n(a(3 downto 0)));\n    wait;\n"
       "  end process;\nend;\n",
       "ua.vhd:12:28: Cannot translate into the target language: actual of "
       "an unconstrained formal that is not the name of an object of a "
       "constrained type"},
  };
  for (const Case& c : cases) {
    SCOPED_TRACE(c.file);
    const fs::path d = scratch();
    std::string sv;
    std::string log = vhd2sv(d, c.file, c.text, sv);
    EXPECT_NE(log.find(c.error), std::string::npos) << log;
    EXPECT_EQ(sv, "") << log;
  }
}

// A package instance an entity declares among its generics, of the
// entity's generics: refused, as is its entity.
TEST(Translator, PackageInstanceOfAnEntity) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "pkg.vhd", std::ios::binary);
    f << "package slv is\n  generic (N : integer);\n"
         "  subtype slv_t is bit_vector(N - 1 downto 0);\nend package;\n";
  }
  {
    std::ofstream f(d / "ent.vhd", std::ios::binary);
    f << "entity ent is\n  generic (WIDTH : integer;\n"
         "    package slv_pkg is new work.slv generic map (N => WIDTH));\n"
         "  port (o : out slv_pkg.slv_t);\nend ent;\n"
         "architecture beh of ent is\nbegin\n  o <= (others => '1');\n"
         "end architecture beh;\n";
  }
  std::string log;
  run(d,
      "-parse -top ent -vhd2sv -o \"" + (d / "out").string() + "\" \"" +
          (d / "pkg.vhd").string() + "\" \"" + (d / "ent.vhd").string() + "\"",
      log);
  log = generic(log);
  EXPECT_NE(log.find("ent.vhd:1:1: Cannot translate into the target "
                     "language: package instance slv_pkg declared in the "
                     "unit ent"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "pkg.sv")) << log;
  EXPECT_FALSE(fs::exists(d / "out" / "ent.sv")) << log;
}

// Two entities of one name in two libraries (-map): SystemVerilog has one
// name space of modules, so their instances are refused.
TEST(Translator, EntityOfTwoLibraries) {
  const fs::path d = scratch();
  fs::create_directories(d / "l1");
  {
    std::ofstream f(d / "c.vhd", std::ios::binary);
    f << "entity c is port (a, b : in bit; y : out bit); end;\n"
         "architecture rtl of c is begin y <= a xor b; end;\n";
  }
  {
    std::ofstream f(d / "l1" / "c.vhd", std::ios::binary);
    f << "entity c is port (a, b : in bit; y : out bit); end;\n"
         "architecture rtl of c is begin y <= a and b; end;\n";
  }
  {
    std::ofstream f(d / "libs.map", std::ios::binary);
    f << "library lib1 l1/c.vhd;\n";
  }
  {
    std::ofstream f(d / "top.vhd", std::ios::binary);
    f << "library lib1;\nentity top is\n"
         "  port (a, b : in bit; y0, y1 : out bit);\nend;\n"
         "architecture rtl of top is\nbegin\n"
         "  i0: entity work.c port map (a => a, b => b, y => y0);\n"
         "  i1: entity lib1.c port map (a => a, b => b, y => y1);\nend;\n";
  }
  std::string log;
  run(d,
      "-parse -map libs.map -vhd2sv -o \"" + (d / "out").string() +
          "\" c.vhd top.vhd",
      log);
  log = generic(log);
  EXPECT_NE(log.find("top.vhd:7:3: Cannot translate into the target "
                     "language: entity c of two libraries"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "top.sv")) << log;
}

// The options need an output directory, and -sv2vhd is not there yet.
TEST(Translator, Refusals) {
  const fs::path d = scratch();
  std::string log;
  run(d, "-parse -vhd2sv" + src("ip/leaf.vhd"), log);
  EXPECT_NE(log.find("-vhd2sv needs -o <dir>"), std::string::npos) << log;
  log.clear();
  run(d, "-parse -sv2vhd" + src("util/parity.sv"), log);
  EXPECT_NE(log.find("-sv2vhd needs -o <dir>"), std::string::npos) << log;
}

// -sv2vhd on a mixed project: SystemVerilog translated, VHDL copied, the
// support package first in the file list, a refused file not written.
TEST(Translator, Sv2VhdProject) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path p = fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateSv2Vhd";
  std::string args = "-parse -sv2vhd -o \"" + out.string() + "\"";
  for (const char* f :
       {"ip/cnt.sv", "rtl/top.sv", "rtl/fn.sv", "util/parity.vhd"})
    args += " \"" + (p / f).string() + "\"";
  std::string log;
  run(d, args, log);
  log = generic(log);
  EXPECT_NE(log.find("rtl/fn.sv:5:12: Cannot translate into the target "
                     "language: function that reads or writes a signal of "
                     "its module: a"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(out / "rtl" / "fn.vhd"));
  for (const char* f :
       {"sv2vhd_pkg.vhd", "ip/cnt.vhd", "rtl/top.vhd", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(p / "expected" / f));
  }
  EXPECT_EQ(readFile(out / "util" / "parity.vhd"),
            readFile(p / "util" / "parity.vhd"));
}

// A parameter with no type has the type of its value: `1'b0` is one bit,
// not a 32-bit integer, so `{4{BAD}}` is 4 bits, a generic of that width.
// An override `.P(1'b1)` of an integer default would change the generic's
// type: a named refusal.
TEST(Translator, UntypedSizedParameter) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "p.sv");
    f << "module leaf #(parameter BAD = 1'b0) (input logic m,\n"
         "    input logic [3:0] x, output logic [3:0] y);\n"
         "  assign y = m ? {4{BAD}} : x;\n"
         "endmodule\n"
         "module q #(parameter P = 1) (input logic i, output logic o);\n"
         "  assign o = i ^ P;\n"
         "endmodule\n"
         "module top(input logic m, input logic [3:0] x,\n"
         "    output logic [3:0] y, output logic o);\n"
         "  leaf i0 (.m(m), .x(x), .y(y));\n"
         "  q #(.P(1'b1)) i1 (.i(m), .o(o));\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out p.sv", log);
  log = generic(log);
  // Of a sized default, the parameter is a vector of its width
  // (Translator.VectorParameters).
  EXPECT_EQ(log.find("p.sv:1:25: Cannot translate"), std::string::npos) << log;
  EXPECT_NE(log.find("p.sv:11:17: Cannot translate into the target "
                     "language: parameter with no type and a sized value"),
            std::string::npos)
      << log;
}

// The process variable of a signal named by a VHDL keyword, `\out\`, is
// the extended identifier `\v_out\`, not `v_\out\`.
TEST(Translator, ExtendedIdentifierVariable) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "k.sv");
    f << "module k(input logic a, input logic b, output logic o);\n"
         "  reg out;\n"
         "  always @(*) out = a & b;\n"
         "  assign o = out;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out k.sv", log);
  const std::string vhd = readFile(d / "out" / "k.vhd");
  EXPECT_NE(vhd.find("variable \\v_out\\ : std_logic;"), std::string::npos)
      << vhd << log;
  EXPECT_EQ(vhd.find("v_\\"), std::string::npos) << vhd;
}

// A `$unit` parameter a module reads (#5056): an integer one is its value,
// which the entity's ports can read; one of a vector type is a constant of
// the architecture, refused in a port declaration, which could not name it.
// One the module does not read is left out, and a parameter of the module
// hides the `$unit` one of its name.
TEST(Translator, UnitParameters) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "u.sv");
    f << "parameter W = 4;\n"
         "parameter N = W * 2;\n"
         "parameter logic [3:0] K = 4'hA;\n"
         "parameter UNUSED = 7;\n"
         "parameter P = 3;\n"
         "module u #(parameter P = 1) (input logic [N-1:0] a,\n"
         "    output logic [N-1:0] y, output logic [3:0] kv,\n"
         "    output logic [7:0] pv);\n"
         "  assign y = ~a;\n"
         "  assign kv = K;\n"
         "  assign pv = P;\n"
         "endmodule\n";
    std::ofstream g(d / "v.sv");
    g << "parameter logic [3:0] WV = 4;\n"
         "module v(input logic [WV-1:0] a, output logic [WV-1:0] y);\n"
         "  assign y = a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out u.sv", log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "u.vhd");
  EXPECT_NE(vhd.find("a : in std_logic_vector((8 - 1) downto 0);"),
            std::string::npos)
      << vhd << log;
  EXPECT_NE(vhd.find("constant K : std_logic_vector(3 downto 0) := \"1010\";"),
            std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("P : integer := 1"), std::string::npos) << vhd;
  EXPECT_EQ(vhd.find("UNUSED"), std::string::npos) << vhd;
  EXPECT_EQ(vhd.find("constant P"), std::string::npos) << vhd;
  EXPECT_EQ(vhd.find("constant N"), std::string::npos) << vhd;
  run(d, "-parse -sv2vhd -o out2 v.sv", log);
  EXPECT_NE(log.find("v.sv:1:23: Cannot translate into the target language: "
                     "`$unit` parameter of a vector type in a port "
                     "declaration"),
            std::string::npos)
      << log;
}

// A literal parameter of type `int` is its two-state 32-bit value (IEEE
// 1800-2023 6.11): X and Z bits are 0, bits beyond 32 dropped, an octal
// literal read; `int unsigned` stays unsigned (#5056).
TEST(Translator, TwoStateIntParameters) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "i.sv");
    f << "module i(output logic [31:0] oa, ob, oc, oe, og, oh, oj);\n"
         "  localparam int A = '1;\n"
         "  localparam int B = 32'hdeadbeef;\n"
         "  localparam int C = 4'bxxxx;\n"
         "  localparam int E = 32'o7_7_7;\n"
         "  localparam int unsigned G = 32'hzz;\n"
         "  localparam int H = 32'so7;\n"
         "  localparam int J = 4'sb1101;\n"
         "  assign oa = A;\n"
         "  assign ob = B;\n"
         "  assign oc = C;\n"
         "  assign oe = E;\n"
         "  assign og = G;\n"
         "  assign oh = H;\n"
         "  assign oj = J;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out i.sv", log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "i.vhd");
  for (const char* c :
       {"constant A : integer := -1;", "constant B : integer := -559038737;",
        "constant C : integer := 0;", "constant E : integer := 511;",
        "constant G : integer := 0;", "constant H : integer := 7;",
        "constant J : integer := -3;"})
    EXPECT_NE(vhd.find(c), std::string::npos) << c << "\n" << vhd;
}

// An initial process the declarations' values cannot hold, one that reads
// a signal or declares a variable, is a process that runs once and waits:
// its blocking assignments are to variables, which set their signals at
// its end (#5056).  A static variable of its block may be initialized from
// a signal, at the block's entry.  A signal another process writes too is
// refused (two drivers).
TEST(Translator, InitialProcessOnce) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "i.sv");
    f << "module i(output logic [3:0] o, output logic [3:0] q);\n"
         "  logic [3:0] u = 4'h5;\n"
         "  initial begin\n"
         "    logic [3:0] t = u;\n"
         "    q = t + 4'h1;\n"
         "    o = q ^ u;\n"
         "  end\n"
         "endmodule\n";
    std::ofstream g(d / "j.sv");
    g << "module j(input logic c, output logic [3:0] o);\n"
         "  logic [3:0] u = 4'h5;\n"
         "  initial o = u;\n"
         "  always_ff @(posedge c) o <= o + 4'h1;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out i.sv", log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "i.vhd");
  for (const char* c :
       {"  process\n", "variable t : std_logic_vector(3 downto 0);",
        "t := std_logic_vector(resize(resize(sv_u(u)", "q <= v_q;", "o <= v_o;",
        "    wait;\n  end process;"})
    EXPECT_NE(vhd.find(c), std::string::npos) << c << "\n" << vhd;
  run(d, "-parse -sv2vhd -o out2 j.sv", log);
  EXPECT_NE(log.find("Cannot translate into the target language: signal "
                     "written by two processes"),
            std::string::npos)
      << log;
}

// $display, $write and their radix forms write their text to
// std.textio.output, its specifiers and escapes translated (#5056); $info,
// $warning, $error, $fatal are reports of their severity.  An initial
// process of them runs once.  Refused, each by its reason: $monitor and
// $strobe, a display in a combinational process, %t, %m, a field width of
// %h, and %s of a value that is not a literal.
TEST(Translator, DisplayTasks) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "p.sv");
    f << "module p(input logic c, input logic [7:0] a);\n"
         "  logic signed [7:0] s = -8'sd5;\n"
         "  initial begin\n"
         "    $display(\"[%d] [%0d] [%5d] [%h] [%0x] [%b] [%o] [%c] [%s] "
         "%%\",\n"
         "             a, a, a, a, a, a, a, 8'h41, \"str\");\n"
         "    $display(a, \" and \", s);\n"
         "    $displayh(a);\n"
         "    $write(\"t\\tq\\n\");\n"
         "    $display();\n"
         "    $info(\"i %0d\", a);\n"
         "    $fatal(1, \"f\");\n"
         "  end\n"
         "  always_ff @(posedge c) $warning(\"w %h\", a);\n"
         "endmodule\n";
  }
  const char* bad[][2] = {
      {"mo", "  initial $monitor(a);\n"},
      {"st", "  always_ff @(posedge c) $strobe(a);\n"},
      {"cb", "  always_comb $display(a);\n"},
      {"tt", "  initial $display(\"%t\", a);\n"},
      {"mm", "  initial $display(\"%m\");\n"},
      {"hw", "  initial $display(\"%4h\", a);\n"},
      {"sv", "  initial $display(\"%s\", a);\n"},
  };
  std::string files;
  for (const auto& b : bad) {
    std::ofstream f(d / (std::string(b[0]) + ".sv"));
    f << "module " << b[0] << "(input logic c, input logic [7:0] a);\n"
      << b[1] << "endmodule\n";
    files += std::string(" ") + b[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out p.sv", log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "p.vhd");
  for (const char* x : {
           "std.textio.write(std.textio.output, string'(\"[\") & "
           "sv_fmt_d(sv_u(a), false, -1) & string'(\"] [\") & "
           "sv_fmt_d(sv_u(a), false, 0) & string'(\"] [\") & "
           "sv_fmt_d(sv_u(a), false, 5) & string'(\"] [\") & "
           "sv_fmt_r(sv_u(a), 4, -1) & string'(\"] [\") & "
           "sv_fmt_r(sv_u(a), 4, 0) & string'(\"] [\") & "
           "sv_fmt_r(sv_u(a), 1, -1) & string'(\"] [\") & "
           "sv_fmt_r(sv_u(a), 3, -1) & string'(\"] [\") & "
           "sv_fmt_c(unsigned'(\"01000001\")) & string'(\"] [str] %\") & "
           "LF);",
           "sv_fmt_d(sv_u(a), false, -1) & string'(\" and \") & "
           "sv_fmt_d(sv_u(s), true, -1) & LF);",
           "std.textio.write(std.textio.output, sv_fmt_r(sv_u(a), 4, -1) & "
           "LF);",
           "std.textio.write(std.textio.output, string'(\"t\") & "
           "character'val(9) & \"q\" & character'val(10));",
           "std.textio.write(std.textio.output, string'(\"\") & LF);",
           "report string'(\"i \") & sv_fmt_d(sv_u(a), false, 0) severity "
           "note;",
           "report string'(\"f\") severity failure;",
           "report string'(\"w \") & sv_fmt_r(sv_u(a), 4, -1) severity "
           "warning;",
           "    wait;\n  end process;",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd;
  run(d, "-parse -sv2vhd -o out2" + files, log);
  log = generic(log);
  for (const char* x : {
           "mo.sv:2:11: Cannot translate into the target language: initial "
           "process with a system task: $monitor",
           "st.sv:2:26: Cannot translate into the target language: system "
           "task $strobe (it prints at the end of a time step)",
           "cb.sv:2:15: Cannot translate into the target language: system "
           "task $display in a combinational process",
           "tt.sv:2:20: Cannot translate into the target language: format "
           "specifier %t (time)",
           "mm.sv:2:20: Cannot translate into the target language: format "
           "specifier %m (the hierarchical name of the scope)",
           "hw.sv:2:20: Cannot translate into the target language: format "
           "field width of %h",
           "sv.sv:2:26: Cannot translate into the target language: %s of a "
           "value that is not a string literal",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
}

// An output port of a wire that nothing drives is Z (IEEE 1800-2023
// 6.6.1): its VHDL port too.  One an assignment drives, or of a variable,
// has no default.
TEST(Translator, UndrivenOutputNet) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "z.sv");
    f << "module z(input logic a, output wire y, output wire w,\n"
         "    output wire [3:0] v, output logic [3:0] u);\n"
         "  assign y = a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out z.sv", log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "z.vhd");
  for (const char* x :
       {"    y : out std_logic;\n", "    w : out std_logic := 'Z';\n",
        "    v : out std_logic_vector(3 downto 0) := (others => 'Z');\n",
        "    u : out std_logic_vector(3 downto 0));\n"})
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd;
}

// An unpacked array of one dimension is a signal of its own array type.  A
// signal index is translated only when every value of it is an element:
// `r[a]` with `a` of 2 bits over 4 elements, not `s[b]` with `b` of 3 bits.
TEST(Translator, ArrayElements) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "r.sv");
    f << "module r(input logic clk, input logic [1:0] a, input logic [3:0] "
         "d,\n"
         "    output logic [3:0] q);\n"
         "  logic [3:0] mem [4];\n"
         "  always_ff @(posedge clk) mem[a] <= d;\n"
         "  assign q = mem[a];\n"
         "endmodule\n"
         "module s(input logic [2:0] b, input logic [3:0] d,\n"
         "    output logic [3:0] q);\n"
         "  logic [3:0] mem [5];\n"
         "  assign mem[0] = d;\n"
         "  assign q = mem[b];\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out r.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("r.sv:11:18: Cannot translate into the target "
                     "language: array index that may be out of range"),
            std::string::npos)
      << log;
  // The file holds a refused module: not written.
  EXPECT_FALSE(fs::exists(d / "out" / "r.vhd"));
  {
    std::ofstream f(d / "t.sv");
    f << "module t(input logic clk, input logic [1:0] a, input logic [3:0] "
         "d,\n"
         "    output logic [3:0] q);\n"
         "  logic [3:0] mem [4];\n"
         "  always_ff @(posedge clk) mem[a] <= d;\n"
         "  assign q = mem[a];\n"
         "endmodule\n";
  }
  log.clear();
  run(d, "-parse -sv2vhd -o out2 t.sv", log);
  const std::string vhd = readFile(d / "out2" / "t.vhd");
  EXPECT_NE(vhd.find("type mem_type is array (0 to 3) of mem_elem;"),
            std::string::npos)
      << vhd << log;
  EXPECT_NE(vhd.find("if sv_known("), std::string::npos) << vhd;
}

// A part select at a signal base may leave the vector: it reads through a
// function of the architecture whose bits beyond the vector are X, where a
// VHDL slice would stop the simulation.
TEST(Translator, DynamicPartSelect) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "q.sv");
    f << "module q(input logic [5:0] b, input logic [31:0] d,\n"
         "    output logic [3:0] u);\n"
         "  assign u = d[b +: 4];\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out q.sv", log);
  const std::string vhd = readFile(d / "out" / "q.vhd");
  EXPECT_NE(vhd.find("function sv_part0(x : std_logic_vector; i : unsigned) "
                     "return unsigned is"),
            std::string::npos)
      << vhd << log;
  EXPECT_NE(vhd.find("if lo + k >= 0 and lo + k <= 31 then"), std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("u <= std_logic_vector(resize(resize(sv_part0(d, "),
            std::string::npos)
      << vhd;
}

// An array port's types are in a package of the file, which the entity
// uses.
TEST(Translator, ArrayPort) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "ap.sv");
    f << "module ap(input logic [3:0] arr [4], input logic [1:0] i,\n"
         "    output logic [3:0] y);\n"
         "  assign y = arr[i];\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out ap.sv", log);
  const std::string vhd = readFile(d / "out" / "ap.vhd");
  EXPECT_NE(vhd.find("package ap_types is\n"
                     "  subtype arr_elem is std_logic_vector(3 downto 0);\n"
                     "  type arr_type is array (0 to 3) of arr_elem;\n"
                     "end package ap_types;"),
            std::string::npos)
      << vhd << log;
  EXPECT_NE(vhd.find("use work.ap_types.all;\n\nentity ap is"),
            std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("arr : in arr_type;"), std::string::npos) << vhd;
}

// A packed structure, union or enumeration of an unsigned base is the
// vector of its bits: `s.f` is the constant slice of `f` (the last member
// at bit 0), an enumeration constant its value at the width of its type.
// An enumeration of base int (signed) and an unpacked structure stay
// refusals.
TEST(Translator, PackedStructUnionEnum) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "s.sv");
    f << "typedef enum logic [1:0] {IDLE, RUN = 2'd2, DONE} st_t;\n"
         "typedef struct packed { logic [3:0] a; st_t s; logic b; } pk_t;\n"
         "typedef union packed { logic [6:0] raw; pk_t p; } u_t;\n"
         "module s(input pk_t i, input u_t u, output pk_t o,\n"
         "    output logic [3:0] y, output st_t z);\n"
         "  always_comb begin\n"
         "    o = i;\n"
         "    o.b = u.p.a[2];\n"
         "  end\n"
         "  assign y = i.a;\n"
         "  assign z = (i.s == RUN) ? DONE : IDLE;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "b.sv");
    f << "module b(input logic x, output logic o);\n"
         "  enum {P, Q} e;\n"
         "  assign e = x ? P : Q;\n"
         "  assign o = e == P;\n"
         "endmodule\n"
         "module c(input logic x, output logic o);\n"
         "  typedef struct { logic f; } r_t;\n"
         "  r_t r;\n"
         "  assign r.f = x;\n"
         "  assign o = r.f;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out s.sv b.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "s.vhd");
  EXPECT_NE(vhd.find("i : in std_logic_vector(6 downto 0);"), std::string::npos)
      << vhd << log;
  EXPECT_NE(vhd.find("z : out std_logic_vector(1 downto 0)"), std::string::npos)
      << vhd;
  // u.p.a[2]: a is [6:3] of the union, its bit 2 is bit 5.
  EXPECT_NE(vhd.find("v_o(0) := sv_bit(sv_u(u(5)));"), std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("sv_u(i(6 downto 3))"), std::string::npos) << vhd;
  // RUN is 2'd2 at the width of st_t; the comparison reads i.s, [2:1].
  EXPECT_NE(vhd.find("sv_eq(sv_u(i(2 downto 1)), unsigned'(\"10\"))"),
            std::string::npos)
      << vhd;
  EXPECT_NE(log.find("b.sv:2:15: Cannot translate into the target language: "
                     "enumeration of base type int (signed)"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("Cannot translate into the target language: unpacked "
                     "structure"),
            std::string::npos)
      << log;
}

// Signed vectors and the integer types: an operand is sign-extended to the
// width of its context when the context is signed (every operand is), a
// signed relation, division, remainder and >>> are of signed values, and
// a 2-state object starts at 0.  A declaration's initializer that reads a
// signal stays a refusal.
TEST(Translator, SignedTypes) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "s.sv");
    f << "module s(input logic signed [7:0] a, input logic signed [3:0] b,\n"
         "    input logic [3:0] u, input int k,\n"
         "    output logic signed [9:0] y, output logic [9:0] z,\n"
         "    output logic lt, output logic ltu,\n"
         "    output logic signed [7:0] q, output logic signed [7:0] r,\n"
         "    output logic signed [7:0] sh, output int c,\n"
         "    output bit [3:0] w);\n"
         "  assign y = a + b;\n"
         "  assign z = a + u;\n"
         "  assign lt = a < b;\n"
         "  assign ltu = a < u;\n"
         "  assign q = a / b;\n"
         "  assign r = a % b;\n"
         "  assign sh = a >>> 2;\n"
         "  assign c = $signed(u) + k;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "b.sv");
    f << "module b(input logic [3:0] a, output logic [3:0] o);\n"
         "  logic [3:0] v = a;\n"
         "  assign o = v;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out s.sv b.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "s.vhd");
  EXPECT_NE(vhd.find("k : in std_logic_vector(31 downto 0);"),
            std::string::npos)
      << vhd << log;
  // Signed context: sign-extended; unsigned (a + u): zero-extended.
  EXPECT_NE(vhd.find("y <= std_logic_vector(resize((unsigned(resize(signed("
                     "sv_u(a)), "),
            std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("z <= std_logic_vector(resize((resize(sv_u(a), "),
            std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("lt <= sv_bit(sv_lts("), std::string::npos) << vhd;
  EXPECT_NE(vhd.find("ltu <= sv_bit(sv_lt(resize("), std::string::npos) << vhd;
  EXPECT_NE(vhd.find("sv_divs("), std::string::npos) << vhd;
  EXPECT_NE(vhd.find("sv_mods("), std::string::npos) << vhd;
  EXPECT_NE(vhd.find("sv_sra("), std::string::npos) << vhd;
  // $signed(u): u's bits, sign-extended in the signed context of + k.
  EXPECT_NE(vhd.find("c <= std_logic_vector(resize((unsigned(resize(signed("
                     "sv_u(u)), "),
            std::string::npos)
      << vhd;
  // 2-state outputs start at 0.
  EXPECT_NE(vhd.find("c : out std_logic_vector(31 downto 0) := (others => "
                     "'0');"),
            std::string::npos)
      << vhd;
  EXPECT_NE(vhd.find("w : out std_logic_vector(3 downto 0) := (others => "
                     "'0')"),
            std::string::npos)
      << vhd;
  EXPECT_NE(log.find("b.sv:2:19: Cannot translate into the target language: "
                     "initializer that reads a signal"),
            std::string::npos)
      << log;
}

// Functions and tasks of a module: pure VHDL functions and procedures of
// its architecture, whose objects are named `<function>_<name>`; a call is
// sized by the result's subtype.  A task is called from a combinational
// process; one that reads a signal of its module is refused.
TEST(Translator, FunctionsAndTasks) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "f.sv");
    f << "module f #(parameter W = 4) (input logic [W-1:0] a,\n"
         "    input logic b, output logic [W:0] y, output logic p,\n"
         "    output logic [3:0] s, output logic c);\n"
         "  function automatic logic [W:0] inc(input logic [W-1:0] x,\n"
         "      input logic k);\n"
         "    logic [W:0] t;\n"
         "    t = x + k;\n"
         "    return t;\n"
         "  endfunction\n"
         "  function par;\n"
         "    input [3:0] x;\n"
         "    par = ^x;\n"
         "  endfunction\n"
         "  task automatic addc(input logic [3:0] x, input logic [3:0] w,\n"
         "      output logic [3:0] r, output logic co);\n"
         "    logic [4:0] t;\n"
         "    t = x + w;\n"
         "    r = t[3:0];\n"
         "    co = t[4];\n"
         "  endtask\n"
         "  assign y = inc(a, b);\n"
         "  assign p = par(a[3:0]);\n"
         "  always_comb addc(a[3:0], 4'd3, s, c);\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "g.sv");
    f << "module g(input logic [3:0] a, input logic e,\n"
         "    output logic [3:0] y);\n"
         "  function automatic logic [3:0] m(input logic [3:0] x);\n"
         "    return e ? x : ~x;\n"
         "  endfunction\n"
         "  assign y = m(a);\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out f.sv g.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "f.vhd");
  for (const char* x : {
           "  subtype inc_res_t is std_logic_vector(W downto 0);\n",
           ("  function inc(inc_x : inc_x_t; inc_k : std_logic) return "
            "inc_res_t;\n"),
           "    variable inc_t : inc_t_t;\n",
           "    return inc_res;\n  end function;\n",
           "  function par(par_x : par_x_t) return std_logic is\n",
           "    par_res := sv_bit(sv_xor(sv_u(par_x)));\n",
           ("  procedure addc(addc_x : in addc_x_t; addc_w : in addc_w_t; "
            "addc_r : out addc_r_t; addc_co : out std_logic) is\n"),
           "  end procedure;\n",
           "y <= std_logic_vector(resize(resize(sv_u(inc(",
           "    addc(std_logic_vector(",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_NE(log.find("g.sv:4:12: Cannot translate into the target language: "
                     "function that reads or writes a signal of its "
                     "module: e"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "g.vhd"));
}
// A for loop is a VHDL for loop whose parameter stands for the variable:
// declared by the loop or out of it (only loops use it), up or down; an
// index that stays in the vector is a constant select, one that may leave
// it a select at a signal index.  An unsigned difference that may wrap and
// a body that writes the variable are refused.
TEST(Translator, ForLoops) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "f.sv");
    f << "module f(input logic [7:0] a, output logic [7:0] y,\n"
         "    output logic [7:0] z, output logic [3:0] c);\n"
         "  integer k;\n"
         "  function automatic logic [3:0] ones(input logic [7:0] x);\n"
         "    ones = 0;\n"
         "    for (int i = 0; i < 8; i++) ones = ones + x[i];\n"
         "  endfunction\n"
         "  always_comb\n"
         "    for (k = 7; k >= 0; k = k - 1) y[k] = a[7 - k];\n"
         "  always_comb begin\n"
         "    z = '0;\n"
         "    for (int j = 0; j < 8; j++) z[j + 1] = a[j];\n"
         "  end\n"
         "  assign c = ones(a);\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "g.sv");
    f << "module g(input logic [3:0] a, output logic [3:0] y);\n"
         "  always_comb\n"
         "    for (int unsigned j = 0; j < 4; j++) y[j] = a[j] & (j - 1 < 2);\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "h.sv");
    f << "module h(input logic [3:0] a, output logic [3:0] y);\n"
         "  always_comb\n"
         "    for (int j = 0; j < 4; j++) begin\n"
         "      y[j] = a[j];\n"
         "      j = j + 1;\n"
         "    end\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out f.sv g.sv h.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "f.vhd");
  for (const char* x : {
           "    for sv_loop1 in 0 to 8 - 1 loop\n",
           ("      ones_res := std_logic_vector((sv_u(ones_res) + "
            "resize(sv_u(ones_x(sv_loop1)), 4)));\n"),
           "    for sv_loop2 in 7 downto 0 loop\n",
           "      v_y(sv_loop2) := sv_bit(sv_u(a((7 - sv_loop2))));\n",
           "      if sv_in(v_z, sv_int((sv_loop3 + 1), 32)) then\n",
           "    end loop;\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_EQ(vhd.find("signal k"), std::string::npos) << vhd;
  EXPECT_NE(log.find("g.sv:3:57: Cannot translate into the target language: "
                     "difference of an unsigned loop variable that may "
                     "wrap"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "g.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "h.vhd"));
}
// Generate loops and if / else if / else chains are VHDL generate
// statements, one per branch; a combinational process in a for generate
// and a block name that clashes (VHDL ignores case) are refused.
TEST(Translator, Generate) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "gen.sv");
    f << "module gen #(parameter int N = 4, parameter int INV = 1)\n"
         "    (input logic clk, input logic [N-1:0] a,\n"
         "     output logic [N-1:0] y, output logic [N-1:0] q,\n"
         "     output logic p);\n"
         "  for (genvar i = 0; i < N; i++) begin : bits\n"
         "    logic t;\n"
         "    assign t = a[i] ^ a[N-1-i];\n"
         "    always_ff @(posedge clk) q[i] <= t;\n"
         "  end\n"
         "  if (INV) begin : inv_g\n"
         "    assign y = ~a;\n"
         "  end else begin : pass\n"
         "    assign y = a;\n"
         "  end\n"
         "  if (N > 8) begin : big\n"
         "    assign p = ^a;\n"
         "  end else if (N > 2) begin : mid\n"
         "    assign p = &a;\n"
         "  end else begin : lo\n"
         "    assign p = |a;\n"
         "  end\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "comb.sv");
    f << "module comb(input logic [3:0] a, output logic [3:0] y);\n"
         "  for (genvar i = 0; i < 4; i++) begin : b\n"
         "    always_comb y[i] = a[i];\n"
         "  end\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "clash.sv");
    f << "module clash #(parameter int INV = 1)\n"
         "    (input logic a, output logic y);\n"
         "  if (INV) begin : inv\n"
         "    assign y = ~a;\n"
         "  end\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out gen.sv comb.sv clash.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "gen.vhd");
  for (const char* x : {
           "  bits : for sv_bits_i in 0 to N - 1 generate\n",
           "    signal t : std_logic;\n",
           "        q(sv_bits_i) <= sv_bit(sv_u(t));\n",
           "  end generate bits;\n",
           "  inv_g : if (INV /= 0) generate\n",
           "  pass : if not (INV /= 0) generate\n",
           "  big : if (N > 8) generate\n",
           "  mid : if not (N > 8) and (N > 2) generate\n",
           "  lo : if not (N > 8) and not (N > 2) generate\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_NE(log.find("comb.sv:3:5: Cannot translate into the target "
                     "language: combinational process in a for generate"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("Cannot translate into the target language: generate "
                     "block of a name declared twice: inv"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "comb.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "clash.vhd"));
}
// In an unsigned context wider than 32 bits an operation of integers is
// of the context's width (IEEE 1800-2017 11.8.2): `wide == -1` holds for
// all ones.  A primary is its 32 bits zero-extended; a signed context
// sign-extends.
TEST(Translator, IntegerOperationInWideContext) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "wi.sv");
    f << "module wi #(parameter int N = 5)\n"
         "    (input logic [63:0] wide, output logic e1, e2, e3,\n"
         "     output logic [39:0] y);\n"
         "  assign e1 = (wide == -1);\n"
         "  assign e2 = (wide == N - 6);\n"
         "  assign e3 = (wide == N);\n"
         "  assign y = 0 - 1;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out wi.sv", log);
  const std::string vhd = readFile(d / "out" / "wi.vhd");
  for (const char* x : {
           "sv_neg(sv_intu(1, maximum(wide'length, 32)))",
           ("(sv_intu(N, maximum(wide'length, 32)) - sv_intu(6, "
            "maximum(wide'length, 32)))"),
           "sv_intu(N, maximum(wide'length, 32))",
           "sv_int((0 - 1), maximum(y'length, 32))",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_EQ(vhd.find("sv_intu((-1)"), std::string::npos) << vhd;
}
// A parameter of a bit or vector type, or of no type and a sized value,
// is a std_logic / std_logic_vector generic (a constant for a local
// parameter) of its bits; an override is a literal of the generic map.
TEST(Translator, VectorParameters) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "vp.sv");
    f << "module leaf #(parameter logic [7:0] K = 8'hA5,\n"
         "    parameter bit INV = 1'b0, parameter P = 4'h3)\n"
         "    (input logic [7:0] a, output logic [7:0] y,\n"
         "     output logic z);\n"
         "  localparam logic [3:0] M = {2{2'b10}};\n"
         "  assign y = INV ? ~(a ^ K) : (a ^ K);\n"
         "  assign z = (a[3:0] == M) | K[0] | (a[3:0] == P);\n"
         "endmodule\n"
         "module top(input logic [7:0] a, output logic [7:0] y0, y1,\n"
         "    output logic z0, z1);\n"
         "  leaf u0(.a(a), .y(y0), .z(z0));\n"
         "  leaf #(.K(8'h3C), .INV(1'b1)) u1(.a(a), .y(y1), .z(z1));\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "wp.sv");
    f << "module wp #(parameter int W = 4, parameter logic [W-1:0] Q = '0)\n"
         "    (output logic [W-1:0] y);\n"
         "  assign y = Q;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "up.sv");
    f << "module ul #(parameter P = 4'h3) (output logic [3:0] y);\n"
         "  assign y = P;\n"
         "endmodule\n"
         "module up(output logic [7:0] y);\n"
         "  ul #(.P(8'h12)) u(.y(y[3:0]));\n"
         "  assign y[7:4] = 0;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out vp.sv wp.sv up.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "vp.vhd");
  for (const char* x : {
           "    K : std_logic_vector(7 downto 0) := \"10100101\";\n",
           "    INV : std_logic := '0';\n",
           "    P : std_logic_vector(3 downto 0) := \"0011\");\n",
           "  constant M : std_logic_vector(3 downto 0) := \"1010\";\n",
           "      INV => '1',\n",
           "      K => \"00111100\")\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_NE(log.find("Cannot translate into the target language: parameter "
                     "whose width is a parameter"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("Cannot translate into the target language: parameter "
                     "of no type whose value changes its type"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "wp.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "up.vhd"));
}
// A parameter of a packed structure, union or enumeration is a vector:
// its value the bits of a pattern (in order, or by name and a default),
// a cast, a constant of the enumeration.
TEST(Translator, StructAndEnumParameters) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "sp.sv");
    f << "package spk;\n"
         "  typedef struct packed { logic [3:0] a; logic [7:0] b; } s_t;\n"
         "  typedef struct packed { s_t s; logic [1:0] c; } n_t;\n"
         "  typedef enum logic [1:0] {A, B, C = 2'd3} e_t;\n"
         "  localparam s_t DEF = '{a: 4'h3, b: 8'h21};\n"
         "endpackage\n"
         "module sleaf #(parameter spk::s_t P = spk::DEF,\n"
         "    parameter spk::e_t E = spk::A)\n"
         "    (input logic [7:0] i, output logic [3:0] y,\n"
         "     output logic [7:0] z, output logic [11:0] w,\n"
         "     output logic [13:0] v, output logic [1:0] k);\n"
         "  localparam spk::s_t L = '{b: 8'hA5, default: '0};\n"
         "  localparam spk::s_t CS = spk::s_t'(12'h5A5);\n"
         "  localparam spk::n_t N = '{s: '{4'h1, 8'h80}, c: 2'b10};\n"
         "  assign y = P.a;\n"
         "  assign z = L.b ^ i ^ P.b;\n"
         "  assign w = CS;\n"
         "  assign v = N;\n"
         "  assign k = E;\n"
         "endmodule\n"
         "module sp(input logic [7:0] i, output logic [3:0] y0, y1,\n"
         "    output logic [7:0] z0, z1, output logic [11:0] w0, w1,\n"
         "    output logic [13:0] v0, v1, output logic [1:0] k0, k1);\n"
         "  sleaf u0(.i(i), .y(y0), .z(z0), .w(w0), .v(v0), .k(k0));\n"
         "  sleaf #(.P('{a: 4'h9, b: 8'h7}), .E(spk::C)) u1(.i(i), .y(y1),\n"
         "      .z(z1), .w(w1), .v(v1), .k(k1));\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out sp.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "sp.vhd");
  for (const char* x : {
           "    P : std_logic_vector(11 downto 0) := \"001100100001\";\n",
           "    E : std_logic_vector(1 downto 0) := \"00\");\n",
           "  constant L : std_logic_vector(11 downto 0) := "
           "\"000010100101\";\n",
           "  constant CS : std_logic_vector(11 downto 0) := "
           "\"010110100101\";\n",
           "  constant N : std_logic_vector(13 downto 0) := "
           "\"00011000000010\";\n",
           "sv_u(P(11 downto 8))",
           "      E => \"11\",\n",
           "      P => \"100100000111\")\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
}
// The definition's connections are checked against the elaborated
// instances' (an empty positional one, a `.name` one are held since
// #4971); an instance output on an input port of the module is refused
// (VHDL does not let it drive one).
TEST(Translator, InstanceConnections) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "pos.sv");
    f << "module pos(input logic clk, output logic q);\n"
         "  dff u0 (q, , clk);\n"
         "endmodule\n"
         "module dff(output logic q, output logic qb, input logic clk);\n"
         "  assign q = clk;\n"
         "  assign qb = ~clk;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "dot.sv");
    f << "module dot(input logic a, output logic y);\n"
         "  inv u(.a, .y(y));\n"
         "endmodule\n"
         "module inv(input logic a, output logic y);\n"
         "  assign y = ~a;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "drv.sv");
    f << "module drv(input logic a);\n"
         "  src u(.y(a));\n"
         "endmodule\n"
         "module src(output logic y);\n"
         "  assign y = 1'b1;\n"
         "endmodule\n";
  }
  {
    // A parameter is its value in the elaborated instance: the same
    // connection.
    std::ofstream f(d / "kc.sv");
    f << "module kc #(parameter logic [1:0] P = 2'd1)\n"
         "    (output logic [1:0] y);\n"
         "  buf2 u0(.a(P), .y(y));\n"
         "endmodule\n"
         "module buf2(input logic [1:0] a, output logic [1:0] y);\n"
         "  assign y = a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out pos.sv dot.sv drv.sv kc.sv", log);
  log = generic(log);
  // The definition holds an empty positional connection and a `.name`
  // one: the guard lets them through, at their places.
  EXPECT_EQ(log.find("connection that the definition does not hold"),
            std::string::npos)
      << log;
  EXPECT_NE(readFile(d / "out" / "pos.vhd").find("      qb => open,\n"),
            std::string::npos)
      << log;
  EXPECT_NE(readFile(d / "out" / "dot.vhd").find("      a => a,\n"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("drv.sv:2:9: Cannot translate into the target language: "
                     "output of an instance connected to an input port"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "drv.vhd"));
  EXPECT_TRUE(fs::exists(d / "out" / "kc.vhd")) << log;
}
TEST(Translator, PackedArrays) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "pa.sv");
    f << "module pleaf #(parameter N = 2, parameter W = 4)\n"
         "    (input logic [N-1:0][W-1:0] a, input logic i,\n"
         "     output logic [W-1:0] o);\n"
         "  assign o = a[i];\n"
         "endmodule\n"
         "module pa(input logic clk, input logic [3:0][7:0] a,\n"
         "    input logic [0:1][3:0] u, input logic [1:0] i,\n"
         "    output logic [7:0] e, output logic b, output logic [3:0] n,\n"
         "    output logic [15:0] s, output logic [3:0] f,\n"
         "    output logic [3:0] o, output logic [3:0][7:0] q);\n"
         "  assign e = a[i];\n"
         "  assign b = a[2][5];\n"
         "  assign n = a[1][7:4];\n"
         "  assign s = a[2:1];\n"
         "  assign f = u[0];\n"
         "  pleaf #(.N(2), .W(4)) l(.a(u), .i(i[0]), .o(o));\n"
         "  always_ff @(posedge clk) begin\n"
         "    q[0] <= a[3];\n"
         "    q[i] <= a[0];\n"
         "  end\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "pc.sv");
    f << "module pc(input logic [1:0] i, input logic [3:0][7:0] d,\n"
         "    output logic [15:0] q);\n"
         "  assign q = d[i +: 2];\n"
         "endmodule\n";
  }
  {
    // A typedef of a packed array repeats its element type's range; an
    // index may be a part select of another signal.
    std::ofstream f(d / "pt.sv");
    f << "package pk;\n"
         "  typedef logic [7:0] e_t;\n"
         "  typedef e_t [1:0] s_t;\n"
         "endpackage\n"
         "module pt(input logic [15:0] r, input logic [3:0] sel,\n"
         "    output logic [7:0] o, output logic [1:0] p);\n"
         "  pk::s_t v;\n"
         "  logic [1:0][3:0][1:0] w;\n"
         "  assign v = r;\n"
         "  assign w = {r, r};\n"
         "  assign o = v[1];\n"
         "  assign p = w[0][sel[1:0]];\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out pa.sv pc.sv pt.sv", log);
  log = generic(log);
  const std::string pt = readFile(d / "out" / "pt.vhd");
  for (const char* x : {
           "  signal v : std_logic_vector(15 downto 0);\n",
           "sv_u(v(15 downto 8))",
           "sv_pk0(w, 0, sv_u(sel(1 downto 0)))",
       })
    EXPECT_NE(pt.find(x), std::string::npos) << x << "\n" << pt << log;
  const std::string vhd = readFile(d / "out" / "pa.vhd");
  for (const char* x : {
           "    a : in std_logic_vector(31 downto 0);\n",
           "    u : in std_logic_vector(7 downto 0);\n",
           "(((N - 1) + 1) * ((W - 1) + 1)) - 1 downto 0);\n",
           "sv_pk0(a, 0, sv_u(i))",
           "  b <= sv_bit(sv_u(a(21)));\n",
           "sv_u(a(15 downto 12))",
           "sv_u(a(23 downto 8))",
           "sv_u(u(7 downto 4))",
           "    if not sv_known(i0) or i0 > 3 then\n",
           "    lo := lo + to_integer(i0) * 8;\n",
           "      q(7 downto 0) <= ",
           "      for sv_loop1 in 0 to 3 loop\n",
           "        if sv_known(sv_u(i)) and sv_u(i) = sv_loop1 then\n",
           "          q(sv_loop1 * 8 + 8 - 1 downto sv_loop1 * 8) <= ",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_NE(log.find("pc.sv:3:16: Cannot translate into the target language: "
                     "indexed part select of a packed array at a signal base"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "pc.vhd"));
}
// VHDL analyses an entity before the architecture that instantiates it:
// of a file's modules, each comes after the ones it instantiates, in the
// source order otherwise.
// A member of an element of an array of packed structures, `q[i].f`: a
// slice of the element, `q(i)(3 downto 0)`; a write at a signal index in a
// process is guarded by the test that the index is known.
TEST(Translator, ArrayElementMembers) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "am.sv");
    f << "typedef struct packed { logic v; logic [3:0] d; } am_t;\n"
         "module am(input logic clk, input logic [1:0] wi, ri,\n"
         "    input logic [3:0] din, output logic [3:0] q,\n"
         "    output logic qv, output logic [3:0] c);\n"
         "  am_t tbl [4];\n"
         "  am_t w [2];\n"
         "  always_ff @(posedge clk) begin\n"
         "    tbl[wi].v <= 1'b1;\n"
         "    tbl[wi].d <= din;\n"
         "  end\n"
         "  assign q = tbl[ri].d;\n"
         "  assign qv = tbl[ri].v;\n"
         "  assign w[0].d = din;\n"
         "  assign w[0].v = 1'b1;\n"
         "  assign w[1] = '0;\n"
         "  assign c = w[0].d[3:0] ^ w[1].d;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "ac.sv");
    f << "typedef struct packed { logic v; logic [3:0] d; } ac_t;\n"
         "module ac(input logic [1:0] i, input logic [3:0] din,\n"
         "    output logic [3:0] q);\n"
         "  ac_t t [4];\n"
         "  assign t[i].d = din;\n"
         "  assign q = t[0].d;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out am.sv ac.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "am.vhd");
  for (const char* x : {
           "sv_u(tbl(to_integer(resize(sv_u(ri), 2)))(3 downto 0))",
           "sv_u(tbl(to_integer(resize(sv_u(ri), 2)))(4))",
           "if sv_known(resize(sv_u(wi), 2)) then\n",
           "tbl(to_integer(resize(sv_u(wi), 2)))(3 downto 0) <=",
           "  w(0)(3 downto 0) <=",
           "  w(0)(4) <=",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_NE(log.find("ac.sv:5:10: Cannot translate into the target language: "
                     "continuous assignment to an element of a signal index"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "ac.vhd"));
}

// An initial process of constants sets the values of its objects at time
// 0: their declarations' initial values.  One that reads a signal is a
// process (InitialProcessOnce); others are refused.
TEST(Translator, InitialProcesses) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "ip.sv");
    f << "module ip #(parameter bit SKIP = 0) (input logic clk,\n"
         "    input logic [1:0] ra, output logic [3:0] q, m,\n"
         "    output logic [7:0] k, output logic fl);\n"
         "  logic [3:0] r;\n"
         "  logic [3:0] mem [4];\n"
         "  logic [7:0] c;\n"
         "  logic [1:0] w [2];\n"
         "  initial begin\n"
         "    w[0] = 2'd1;\n"
         "    w[1] = 2'd2;\n"
         "    r = 4'h5;\n"
         "    c = 8'd200;\n"
         "    fl = 1'b1;\n"
         "    if (!SKIP)\n"
         "      for (int i = 0; i < 3; i++) mem[i] = i + 1;\n"
         "  end\n"
         "  always_ff @(posedge clk) begin\n"
         "    r <= r + 1;\n"
         "    fl <= ~fl;\n"
         "  end\n"
         "  assign q = r;\n"
         "  assign m = mem[ra];\n"
         "  assign k = c;\n"
         "endmodule\n";
  }
  const char* bad[][2] = {
      {"id", "  logic a;\n  initial #1 a = 1;\n  assign o = a;\n"},
      {"is",
       "  logic a;\n  initial begin a = 1; $monitor(a); end\n"
       "  assign o = a;\n"},
      {"ic",
       "  logic a;\n  initial a = 1;\n  always @(i) a = i;\n"
       "  assign o = a;\n"},
  };
  std::string files;
  for (const auto& b : bad) {
    std::ofstream f(d / (std::string(b[0]) + ".sv"));
    f << "module " << b[0] << "(input logic i, output logic o);\n"
      << b[1] << "endmodule\n";
    files += std::string(" ") + b[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out ip.sv" + files, log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "ip.vhd");
  for (const char* x : {
           "    fl : out std_logic := '1');\n",
           "  signal r : std_logic_vector(3 downto 0) := \"0101\";\n",
           "  signal c : std_logic_vector(7 downto 0) := \"11001000\";\n",
           "  signal w : w_type := (0 => \"01\", 1 => \"10\");\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  // Of some elements, the others X.
  const std::string mem =
      "  signal mem : mem_type := (0 => \"0001\", 1 => \"0010\", 2 => "
      "\"0011\", others => (others => 'X'));\n";
  EXPECT_NE(vhd.find(mem), std::string::npos) << vhd;
  EXPECT_EQ(vhd.find("initial"), std::string::npos) << vhd;
  for (const char* x : {
           "id.sv:3:11: Cannot translate into the target language: initial "
           "process with a delay or an event control",
           "is.sv:3:24: Cannot translate into the target language: initial "
           "process with a system task: $monitor",
           "Cannot translate into the target language: object that an "
           "initial process and a process that is not clocked or a "
           "continuous assignment write: a",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const auto& b : bad)
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(b[0]) + ".vhd")));
}

// A port of another name than its net (`.a(n)`), two of one net, or of an
// expression (`.a({x, y})`) are refused: a VHDL port is its object.
TEST(Translator, PortExpressions) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"pa",
       "module pa(.A(n), i);\n  output n;\n  input i;\n  wire n;\n"
       "  assign n = i;\nendmodule\n"},
      {"pb",
       "module pb(.A(n), .B(n), i);\n  output n;\n  input i;\n"
       "  wire n;\n  assign n = i;\nendmodule\n"},
      {"pc",
       "module pc(.op({x, y}));\n  output x;\n  output y;\n"
       "endmodule\n"},
      {"pd",
       "module pd(n, i);\n  output n;\n  input i;\n"
       "  assign n = i;\nendmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  for (const char* x : {"pa.sv:1:12:", "pb.sv:1:12:", "pc.sv:1:12:"})
    EXPECT_NE(log.find(std::string(x) +
                       " Cannot translate into the target language: port "
                       "whose expression is not its own name"),
              std::string::npos)
        << x << "\n"
        << log;
  for (const char* x : {"pa", "pb", "pc"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(x) + ".vhd")));
  const std::string vhd = readFile(d / "out" / "pd.vhd");
  EXPECT_NE(vhd.find("  n <= sv_bit(sv_u(i));\n"), std::string::npos)
      << vhd << log;
}

// X and Z literals are unsigned of 'X' and 'Z' bits, and an inout port of
// a net is a VHDL inout, connected to a net or an inout port.
TEST(Translator, XzLiteralsAndInouts) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "xz.sv");
    f << "module drv(input logic oe, input logic [3:0] d,\n"
         "    inout wire [3:0] bus, output logic [3:0] seen);\n"
         "  assign bus = oe ? d : 'z;\n"
         "  assign seen = bus;\n"
         "endmodule\n"
         "module xz(input logic oe, input logic a, input logic [3:0] d,\n"
         "    inout wire [3:0] pad, output logic [3:0] seen,\n"
         "    output wire y, output logic [3:0] k);\n"
         "  drv u(.oe(oe), .d(d), .bus(pad), .seen(seen));\n"
         "  assign y = oe ? a : 1'bz;\n"
         "  assign k = 4'b1x0z;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out xz.sv", log);
  log = generic(log);
  const std::string vhd = readFile(d / "out" / "xz.vhd");
  for (const char* x : {
           "    \\bus\\ : inout std_logic_vector(3 downto 0);\n",
           "    pad : inout std_logic_vector(3 downto 0);\n",
           "      \\bus\\ => pad,\n",
           " - 1 downto 0 => 'Z')",
           "unsigned'(\"Z\")",
           "unsigned'(\"1X0Z\")",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
}

// A concurrent assertion is no logic of the design: it is left out, with a
// warning and a comment in the VHDL, its generate blocks' too.
TEST(Translator, DroppedConcurrentAssertions) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "ca.sv");
    f << "module ca(input logic clk, input logic a, output logic q);\n"
         "  always_ff @(posedge clk) q <= a;\n"
         "  for (genvar i = 0; i < 1; i++) begin : g\n"
         "    assert property (@(posedge clk) a |-> ##1 q);\n"
         "  end\n"
         "  cover property (@(posedge clk) q);\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out ca.sv", log);
  log = generic(log);
  for (const char* x : {
           "ca.sv:4:5: Left out of the translation: "
           "concurrent assertion dropped (assert property)",
           "ca.sv:6:3: Left out of the translation: "
           "concurrent assertion dropped (cover property)",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  const std::string vhd = readFile(d / "out" / "ca.vhd");
  EXPECT_NE(vhd.find("begin\n"
                     "  -- sv2vhd: dropped concurrent assertion (assert "
                     "property) at ca.sv:4\n"
                     "  -- sv2vhd: dropped concurrent assertion (cover "
                     "property) at ca.sv:6\n"),
            std::string::npos)
      << vhd;
}

// An interface is flattened: a member of an interface instance is a signal
// `<instance>_<member>`, of an interface port a port `<port>_<member>`
// of the direction of its modport, else of its use.  The interface's file
// holds only a comment.
TEST(Translator, Interfaces) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"bus_if",
       "interface bus_if;\n"
       "  logic [3:0] data;\n"
       "  logic valid;\n"
       "  modport src(output data, output valid);\n"
       "  modport dst(input data, input valid);\n"
       "endinterface\n"},
      {"mods",
       "module prod(input logic clk, input logic [3:0] d, bus_if.src b);\n"
       "  always_ff @(posedge clk) begin\n"
       "    b.data <= d;\n"
       "    b.valid <= 1'b1;\n"
       "  end\n"
       "endmodule\n"
       "module cons(bus_if b, output logic [3:0] q);\n"
       "  assign q = b.data;\n"
       "endmodule\n"
       "module top(input logic clk, input logic [3:0] d, output logic [3:0] "
       "q);\n"
       "  bus_if u_bus();\n"
       "  prod p(.clk(clk), .d(d), .b(u_bus));\n"
       "  cons c(.b(u_bus), .q(q));\n"
       "endmodule\n"},
      {"ia",
       "module ia(input logic [3:0] d, output logic [3:0] q);\n"
       "  bus_if u();\n"
       "  logic [3:0] U_DATA;\n"
       "  assign u.data = d;\n"
       "  assign q = u.data;\n"
       "endmodule\n"},
      {"ib",
       "module ib(bus_if.dst b, output logic [3:0] q);\n"
       "  assign b.data = 4'd1;\n"
       "  assign q = b.data;\n"
       "endmodule\n"},
      {"ic",
       "module ic(bus_if.src b, output logic [3:0] q);\n"
       "  assign b.valid = 1'b0;\n"
       "  assign q = b.data;\n"
       "endmodule\n"},
      {"id",
       "module idw(bus_if.src b, input logic [3:0] d);\n"
       "  assign b.data = d;\n"
       "  assign b.valid = 1'b1;\n"
       "endmodule\n"
       "module id(input logic [3:0] d, output logic [3:0] q);\n"
       "  bus_if u();\n"
       "  idw w1(.b(u), .d(d));\n"
       "  idw w2(.b(u), .d(d));\n"
       "  assign q = u.data;\n"
       "endmodule\n"},
      {"ie",
       "interface lif;\n"
       "  logic [3:0] a;\n"
       "  logic [3:0] b;\n"
       "  assign b = a + 4'd1;\n"
       "endinterface\n"
       "module ie(input logic [3:0] d, output logic [3:0] q);\n"
       "  lif l();\n"
       "  assign l.a = d;\n"
       "  assign q = l.b;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           "ia.sv:3:15:" + no +
               "flattened interface member of a name declared elsewhere: "
               "U_DATA",
           "ib.sv:1:22:" + no +
               "interface member that its modport declares an input and the "
               "module writes: b.data",
           "ic.sv:1:22:" + no +
               "interface member that its modport declares an output and the "
               "module reads and does not write: b.data",
           "id.sv:6:10:" + no + "interface member of two writers: u.data",
           "ie.sv:7:7:" + no + "interface with a continuous assignment: lif",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* x : {"ia", "ib", "ic", "id", "ie"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(x) + ".vhd"))) << x;
  const std::string ifc = readFile(d / "out" / "bus_if.vhd");
  EXPECT_NE(ifc.find("-- interface bus_if: flattened into the modules that "
                     "use it"),
            std::string::npos)
      << ifc;
  EXPECT_EQ(ifc.find("entity"), std::string::npos) << ifc;
  const std::string vhd = readFile(d / "out" / "mods.vhd");
  for (const char* x : {
           // Of the modport src.
           "    b_data : out std_logic_vector(3 downto 0);\n"
           "    b_valid : out std_logic);\n"
           "end entity prod;",
           "      b_data <= ",
           // No modport: b.data read, b.valid not used.
           "    b_data : in std_logic_vector(3 downto 0);\n"
           "    q : out std_logic_vector(3 downto 0));\n"
           "end entity cons;",
           "  signal u_bus_data : std_logic_vector(3 downto 0);\n"
           "  signal u_bus_valid : std_logic;\n",
           "      b_data => u_bus_data,\n"
           "      b_valid => u_bus_valid);\n",
           "      b_data => u_bus_data,\n"
           "      q => q);\n",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  EXPECT_EQ(vhd.find("u_bus :"), std::string::npos) << vhd;
}

// An interface of parameters of the same values at each of its instances
// is flattened at those values; of values that differ, refused.  The view
// of an interface port keeps the defaults (#4988): the instance connected
// to it holds the values.
TEST(Translator, InterfaceParameters) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"pif",
       "interface pif #(parameter int W = 4, localparam int H = W / 2);\n"
       "  logic [W-1:0] data;\n"
       "  logic [H-1:0] half;\n"
       "  modport src(output data, output half);\n"
       "  modport dst(input data, input half);\n"
       "endinterface\n"},
      {"pu",
       "module pr(input logic [7:0] d, pif.src b);\n"
       "  assign b.data = d;\n"
       "  assign b.half = d[7:4];\n"
       "endmodule\n"
       "module cs(pif.dst b, output logic [7:0] q, output logic [3:0] h);\n"
       "  assign q = b.data;\n"
       "  assign h = b.half;\n"
       "endmodule\n"
       "module pt(input logic [7:0] d, output logic [7:0] q, output logic "
       "[3:0] h);\n"
       "  pif #(.W(8)) u();\n"
       "  pr p(.d(d), .b(u));\n"
       "  cs c(.b(u), .q(q), .h(h));\n"
       "endmodule\n"},
      {"qif",
       "interface qif #(parameter int W = 2);\n"
       "  logic [W-1:0] data;\n"
       "endinterface\n"},
      {"pd",
       "module qu(qif b, input logic [7:0] d);\n"
       "  assign b.data = d[3:0];\n"
       "endmodule\n"
       "module pd(input logic [7:0] d, output logic [7:0] q);\n"
       "  qif u();\n"
       "  qif #(.W(8)) v();\n"
       "  qu x(.b(u), .d(d));\n"
       "  assign v.data = d;\n"
       "  assign q = v.data;\n"
       "endmodule\n"},
      {"rif",
       "interface rif #(parameter int W = 3);\n"
       "  logic [W-1:0] data;\n"
       "endinterface\n"},
      {"pw",
       "module rs(rif b);\n"
       "  assign b.data = '1;\n"
       "endmodule\n"
       "module pw(output logic [21:0] q);\n"
       "  rif #(.W(22)) u();\n"
       "  rs s(.b(u));\n"
       "  assign q = u.data;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  EXPECT_NE(log.find("pd.sv:5:7: Cannot translate into the target language: "
                     "interface parameter of values that differ between its "
                     "instances: qif.W"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "pd.vhd"));
  const std::string pu = readFile(d / "out" / "pu.vhd");
  for (const char* x : {
           "    b_data : out std_logic_vector(7 downto 0);\n"
           "    b_half : out std_logic_vector(3 downto 0));\n",
           "    b_data : in std_logic_vector(7 downto 0);\n"
           "    b_half : in std_logic_vector(3 downto 0);\n",
           "  signal u_data : std_logic_vector(7 downto 0);\n"
           "  signal u_half : std_logic_vector(3 downto 0);\n",
       })
    EXPECT_NE(pu.find(x), std::string::npos) << x << "\n" << pu << log;
  const std::string pw = readFile(d / "out" / "pw.vhd");
  for (const char* x : {
           "    b_data : out std_logic_vector(21 downto 0));\n",
           "  signal u_data : std_logic_vector(21 downto 0);\n",
       })
    EXPECT_NE(pw.find(x), std::string::npos) << x << "\n" << pw << log;
}

// A cast T'(x) (6.24.1): x as if assigned to an object of the type.  A
// size cast N'(x), W'(x), (expr)'(x) keeps the signedness of x; a cast to
// a 2-state type makes an X or Z bit 0 (sv_2s).  A cast to a type
// parameter, and a size that is not positive, are refused.  So is a
// reference to a parameter the translation does not declare.
TEST(Translator, Casts) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"ca",
       "module ca #(parameter int W = 6) (input logic [7:0] a, input logic "
       "signed [3:0] s,\n"
       "    output logic [9:0] y, output logic [9:0] z, output logic [31:0] "
       "i,\n"
       "    output logic [9:0] t, output logic [9:0] b, output logic [1:0] "
       "c);\n"
       "  typedef logic [4:0] t5;\n"
       "  typedef bit [4:0] b5;\n"
       "  assign y = 10'(a + a);\n"
       "  assign z = W'(s);\n"
       "  assign i = int'(s);\n"
       "  assign t = t5'(a);\n"
       "  assign b = b5'(a);\n"
       "  assign c = $clog2(W)'(a);\n"
       "endmodule\n"},
      {"cb",
       "module cb #(parameter type T = logic) (input logic [3:0] a, output "
       "logic [3:0] y);\n"
       "  assign y = {3'b0, T'(a)};\n"
       "endmodule\n"},
      {"cc",
       "module cc(input int x, output int y);\n"
       "  localparam int N = -1;\n"
       "  assign y = N'(x);\n"
       "endmodule\n"},
      {"cd",
       "package cdp;\n"
       "  typedef struct packed { logic [3:0] a; } s_t;\n"
       "  parameter s_t S = '{a: 4'b1010};\n"
       "endpackage\n"
       "module cd(output int o);\n"
       "  assign o = cdp::S;\n"
       "endmodule\n"},
      {"ce",
       "module ce #(parameter int unsigned W = 6) (input logic [7:0] a, output "
       "logic [9:0] e);\n"
       "  assign e = (W)'(a);\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           "cb.sv:2:21:" + no + "cast to a type parameter: T",
           "cc.sv:3:14:" + no + "size cast of a size that is not positive",
           // Of a package, a structure: VHDL would name what it does not
           // declare.
           "cd.sv:6:14:" + no +
               "parameter that the translation does not declare: S",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  EXPECT_FALSE(fs::exists(d / "out" / "cb.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "cc.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "cd.vhd"));
  // (W)'(a): Surelog gives an int type whose Cast_to_expr is W.
  EXPECT_NE(readFile(d / "out" / "ce.vhd")
                .find("resize(sv_u(a), maximum((W), a'length)), (W))"),
            std::string::npos);
  const std::string vhd = readFile(d / "out" / "ca.vhd");
  for (const char* x : {
           // 10'(a + a): the sum of 10 bits.
           "  y <= std_logic_vector(resize(resize(resize((resize(sv_u(a), "
           "maximum(10, a'length)) + resize(sv_u(a), maximum(10, "
           "a'length))), 10), ",
           // W'(s): of the generic, signed as s is.
           "  z <= std_logic_vector(resize(unsigned(resize(signed(resize("
           "unsigned(resize(signed(sv_u(s)), maximum(((W - 1) + 1), "
           "s'length))), ((W - 1) + 1))), ",
           // int'(s): 32 bits, signed, 2-state.
           "  i <= std_logic_vector(resize(unsigned(resize(signed(sv_2s(",
           // A 2-state typedef.
           "  b <= std_logic_vector(resize(resize(sv_2s(resize(resize("
           "sv_u(a), maximum(5, a'length)), 5)), ",
           // $clog2(W)'(a): of the generic.
           "resize(sv_u(a), maximum((sv_clog2(W)), a'length)), "
           "(sv_clog2(W)))",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  const std::string pkg = readFile(d / "out" / "sv2vhd_pkg.vhd");
  EXPECT_NE(pkg.find("function sv_2s(x : unsigned) return unsigned is"),
            std::string::npos);
}

// An immediate assertion: the sequential `assert ... report ... severity`,
// its severity from the failure's system task and its message kept, and a
// comment of its source line.  Of a clocked process it stays in place; of
// a combinational process it goes, under the conditions around it, to a
// postponed process (as a deferred assertion does).  What VHDL cannot say
// is refused by name.
TEST(Translator, ImmediateAssertions) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"ia",
       "module ia(input logic clk, input logic s, input logic [3:0] a, output "
       "logic [3:0] y);\n"
       "  always_comb begin\n"
       "    y = a;\n"
       "    assert (a != 4'd1);\n"
       "    assert (a != 4'd2) else $error(\"two \\\"q\\\" 100%%\");\n"
       "    if (s) assert (a != 4'd3);\n"
       "    else assert final (a != 4'd4) else $warning(\"four\");\n"
       "    case (a)\n"
       "      4'd5: assert #0 (s) else $info(\"five\");\n"
       "      default: ;\n"
       "    endcase\n"
       "  end\n"
       "  always_ff @(posedge clk) begin\n"
       "    assert (a != 4'd6) else $warning(\"six\");\n"
       "    assert (a != 4'd7) else $info(\"seven\");\n"
       "    assert (a != 4'd8) else $fatal(1, \"eight\");\n"
       "    assert (a != 4'd9) else begin $fatal; end\n"
       "  end\n"
       "  always @* begin\n"
       "    assert (a != 4'd10);\n"
       "  end\n"
       "endmodule\n"},
      {"r1",
       "module r1(input logic a, output logic y);\n"
       "  function automatic logic f(input logic x);\n"
       "    assert (x);\n"
       "    return x;\n"
       "  endfunction\n"
       "  assign y = f(a);\n"
       "endmodule\n"},
      {"r2",
       "module r2(input logic a, output logic y);\n"
       "  always_comb begin y = a; assert (a) $display(\"ok\"); end\n"
       "endmodule\n"},
      {"r3",
       "module r3(input logic a, output logic y);\n"
       "  always_comb begin y = a; assert (a) else $display(\"no\"); end\n"
       "endmodule\n"},
      {"r4",
       "module r4(input logic a, output logic y);\n"
       "  always_comb begin y = a; assert (a) else $error(\"v=%0d\", a); end\n"
       "endmodule\n"},
      {"r5",
       "module r5(input logic a, output logic y);\n"
       "  always_comb begin y = a; assert (a) else $error(\"v=%d\"); end\n"
       "endmodule\n"},
      {"r6",
       "module r6(input logic a, output logic y);\n"
       "  always_comb begin\n"
       "    y = a;\n"
       "    assert (a) else begin $error(\"p\"); $error(\"q\"); end\n"
       "  end\n"
       "endmodule\n"},
      {"r7",
       "module r7(input logic a, output logic y);\n"
       "  always_comb begin y = a; assert (a) else $error(\"a\\n\"); end\n"
       "endmodule\n"},
      {"r8",
       "module r8(input logic [1:0] a, output logic [1:0] y);\n"
       "  always_comb begin y = a; assert (y != 0); end\n"
       "endmodule\n"},
      {"r9",
       "module r9(input logic [1:0] a, output logic [1:0] y);\n"
       "  always_comb begin\n"
       "    y = a;\n"
       "    for (int j = 0; j < 2; j++) assert (a[j]);\n"
       "  end\n"
       "endmodule\n"},
      {"r10",
       "module r10(input logic [1:0] a, output logic [1:0] y);\n"
       "  always_comb begin\n"
       "    y = a;\n"
       "    for (int j = 0; j < 2; j++) assert (a[0]);\n"
       "  end\n"
       "endmodule\n"},
      {"r11",
       "module r11(input logic [1:0] a, output logic [1:0] y);\n"
       "  always_comb begin y = a; if (y[0]) assert (a[1]); end\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  const std::string comb = "immediate assertion in a combinational process ";
  for (const std::string& x : {
           "r1.sv:3:5:" + no + "immediate assertion in a function or a task",
           "r2.sv:2:28:" + no + "assertion with a pass action",
           "r3.sv:2:44:" + no +
               "assertion failure action that is not $info, $warning, "
               "$error or $fatal: $display",
           "r4.sv:2:44:" + no + "assertion message with format arguments",
           "r5.sv:2:51:" + no + "assertion message with a format specifier",
           "r6.sv:4:21:" + no +
               "assertion failure action of more than one statement",
           "r7.sv:2:51:" + no + "assertion message with an escape",
           "r8.sv:2:36:" + no + (comb + "that reads a process variable: y"),
           "r9.sv:4:43:" + no + (comb + "that reads a loop variable: j"),
           "r10.sv:4:33:" + no +
               "immediate assertion in a loop of a combinational process",
           "r11.sv:2:38:" + no +
               (comb + "under a condition that reads a process variable: y"),
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f :
       {"r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(f) + ".vhd"))) << f;
  const std::string vhd = readFile(d / "out" / "ia.vhd");
  // The combinational process's assertions: in a postponed process on what
  // the process reads, at time 0 too (always_comb: sv_t0), not at the
  // initialization, under their guards.
  EXPECT_NE(vhd.find("  signal sv_t0 : boolean := false;\n"),
            std::string::npos);
  EXPECT_NE(vhd.find("begin\n  sv_t0 <= true;\n"), std::string::npos);
  const size_t pp = vhd.find(
      "  postponed process (a, s, sv_t0)\n  begin\n    if sv_t0 then\n");
  ASSERT_NE(pp, std::string::npos) << vhd << log;
  const size_t ff = vhd.find("  process (clk)");
  ASSERT_NE(ff, std::string::npos) << vhd;
  const size_t star =
      vhd.find("  postponed process (a)\n  begin\n    if sv_t0 then\n");
  ASSERT_NE(star, std::string::npos) << vhd;
  const std::string combPart = vhd.substr(pp, ff - pp);
  for (const char* x : {
           "      assert sv_is1(sv_ne(",
           "unsigned'(\"0001\"), maximum(a'length, 4)))) severity error;  -- "
           "ia.sv:4\n",
           "maximum(a'length, 4)))) report \"two \"\"q\"\" 100%\" severity "
           "error;  -- ia.sv:5\n",
           "      if sv_is1(sv_truth(sv_u(s))) then\n        assert sv_is1(",
           "severity error;  -- ia.sv:6\n      end if;\n",
           "      if (not sv_is1(sv_truth(sv_u(s)))) then\n        assert "
           "sv_is1(",
           "report \"four\" severity warning;  -- ia.sv:7\n      end if;\n",
           "      if (((resize(sv_u(a), ",
           "report \"five\" severity note;  -- ia.sv:9\n      end if;\n",
       })
    EXPECT_NE(combPart.find(x), std::string::npos) << x << "\n" << vhd;
  const std::string ffPart = vhd.substr(ff, star - ff);
  for (const char* x : {
           "report \"six\" severity warning;  -- ia.sv:14\n",
           "report \"seven\" severity note;  -- ia.sv:15\n",
           "report \"eight\" severity failure;  -- ia.sv:16\n",
           "unsigned'(\"1001\"), maximum(a'length, 4)))) severity failure;  -- "
           "ia.sv:17\n",
       })
    EXPECT_NE(ffPart.find(x), std::string::npos) << x << "\n" << vhd;
  EXPECT_NE(vhd.find("severity error;  -- ia.sv:20\n", star), std::string::npos)
      << vhd;
}

// The variables of a package: signals of its VHDL package, by their
// selected names; an initial process's constant value is the initial
// value.
TEST(Translator, PackageVariables) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"pv",
       "package pk;\n"
       "  int b = 4;\n"
       "  logic [3:0] c;\n"
       "  logic [1:0] v;\n"
       "endpackage\n"
       "module pv(input logic clk, input logic [3:0] d, output int o, "
       "output logic [3:0] q, output logic [1:0] w);\n"
       "  import pk::*;\n"
       "  always_ff @(posedge clk) c <= d;\n"
       "  initial v = 2'd2;\n"
       "  assign o = b;\n"
       "  assign q = c;\n"
       "  assign w = v;\n"
       "endmodule\n"},
      {"r1",
       "package pr1; logic a; endpackage\n"
       "module r1a(input logic x); import pr1::*; assign a = x; endmodule\n"
       "module r1(input logic x, output logic y);\n"
       "  import pr1::*;\n"
       "  r1a u1(.x(x));\n"
       "  r1a u2(.x(x));\n"
       "  assign y = a;\n"
       "endmodule\n"},
      {"r2",
       "package pr2; logic a; endpackage\n"
       "module r2(input logic x, output logic y);\n"
       "  import pr2::*;\n"
       "  always_comb a = x;\n"
       "  assign y = a;\n"
       "endmodule\n"},
      {"r3",
       "package pr3; typedef struct packed { logic p; } s_t; s_t a; "
       "endpackage\n"
       "module r3(output logic y);\n"
       "  import pr3::*;\n"
       "  assign y = a;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           no + "reference to a package variable that is not translated (a "
                "package variable of more than one writer, or of a module of "
                "more than one instance): a",
           no + "reference to a package variable that is not translated (a "
                "package variable a combinational process writes): a",
           no + "reference to a package variable that is not translated (a "
                "package variable that is not of bits): a",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"r1", "r2", "r3"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(f) + ".vhd"))) << f;
  const std::string vhd = readFile(d / "out" / "pv.vhd");
  for (const char* x : {
           "package pk is\n",
           "  signal b : std_logic_vector(31 downto 0) := "
           "std_logic_vector(sv_int(4, 32));\n",
           "  signal c : std_logic_vector(3 downto 0);\n",
           "  signal v : std_logic_vector(1 downto 0) := \"10\";\n",
           "      work.pk.c <= ",
           "  o <= std_logic_vector(resize(unsigned(resize(signed(sv_u("
           "work.pk.b))",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
}

// The calls of functions out of a process: of a generate block's own
// functions, of the module's from a generate block, in a range (folded by
// the elaboration) and in an initializer.
TEST(Translator, FunctionContexts) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"fc",
       "module fc(input logic [3:0] a, output logic [3:0] y [2], output "
       "logic [7:0] z, output logic [f(0)-1:0] w, output logic [31:0] v);\n"
       "  function automatic logic [3:0] f(input logic [3:0] x);\n"
       "    return ~x;\n"
       "  endfunction\n"
       "  for (genvar i = 0; i < 2; i++) begin : g\n"
       "    assign y[i] = f(a) ^ 4'(i);\n"
       "  end\n"
       "  if (1) begin : h\n"
       "    function automatic logic [7:0] k(input logic [3:0] x);\n"
       "      return {x, x};\n"
       "    endfunction\n"
       "    assign z = k(a);\n"
       "  end\n"
       "  logic [f(1)-1:0] n;\n"
       "  assign n = '1;\n"
       "  assign w = n[13:0];\n"
       "  logic [31:0] c = 32'(f(4'd3));\n"
       "  assign v = c;\n"
       "endmodule\n"},
      {"r1",
       "module r1 #(parameter int P = 3)(output logic [3:0] y);\n"
       "  if (1) begin : h\n"
       "    function automatic logic [3:0] k();\n"
       "      return 4'(P);\n"
       "    endfunction\n"
       "    assign y = k();\n"
       "  end\n"
       "endmodule\n"},
      {"r2",
       "module r2(input logic [3:0] a, output logic [3:0] y [2]);\n"
       "  for (genvar i = 0; i < 2; i++) begin : g\n"
       "    function automatic logic [3:0] k(input logic [3:0] x);\n"
       "      return x;\n"
       "    endfunction\n"
       "    assign y[i] = k(a);\n"
       "  end\n"
       "endmodule\n"},
      {"r3",
       "module r3 #(parameter int P = 3)(output logic [f(0)-1:0] y);\n"
       "  function automatic logic [3:0] f(input logic [3:0] x);\n"
       "    return 4'(P);\n"
       "  endfunction\n"
       "  assign y = '0;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           "r1.sv:3:5:" + no +
               "function of a generate block that reads a parameter: P",
           "r2.sv:6:19:" + no + "call of a function of a for generate block: k",
           "r3.sv:1:58:" + no +
               "range that calls a function of a module whose functions read "
               "a parameter: P",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"r1", "r2", "r3"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(f) + ".vhd"))) << f;
  const std::string vhd = readFile(d / "out" / "fc.vhd");
  for (const char* x : {
           "    w : out std_logic_vector(14 downto 0)",
           "  signal n : std_logic_vector(13 downto 0)",
           "  h : if ",
           "  function k(k_x : k_x_t) return k_res_t is\n",
           "sv_u(k(",
           "  signal c : std_logic_vector(31 downto 0) := ",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
  // c is declared after the functions it calls.
  EXPECT_LT(vhd.find("  end function;\n"), vhd.find("  signal c : "));
}

// The variables of the blocks of a process: variables of the VHDL process.
// A static one keeps its value, of its initial value; an automatic one is
// set at each entry of its block.
TEST(Translator, BlockVariables) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"nb",
       "module nb(input logic clk, input logic [3:0] a, output logic [3:0] "
       "y, output logic [3:0] z, output logic [3:0] q);\n"
       "  always_comb begin : b1\n"
       "    logic [3:0] t;\n"
       "    t = a ^ 4'd5;\n"
       "    y = t;\n"
       "  end\n"
       "  always_comb begin\n"
       "    begin : b2\n"
       "      automatic logic [3:0] w = a;\n"
       "      automatic logic [3:0] e;\n"
       "      z = w;\n"
       "    end\n"
       "  end\n"
       "  always_ff @(posedge clk) begin : b3\n"
       "    static logic [3:0] u = 4'd2;\n"
       "    u = u + a;\n"
       "    q <= u;\n"
       "  end\n"
       "endmodule\n"},
      {"r1",
       "module r1(input logic clk, input logic a, output logic q);\n"
       "  always_ff @(posedge clk) begin : b logic t; t <= a; q <= t; end\n"
       "endmodule\n"},
      {"r2",
       "module r2(input logic a, output logic y);\n"
       "  always_comb begin : b logic y; y = a; end\n"
       "endmodule\n"},
      {"r3",
       "module r3(input logic a, output logic y);\n"
       "  typedef struct packed { logic p; } s_t;\n"
       "  always_comb begin : b s_t s; s.p = a; y = s.p; end\n"
       "endmodule\n"},
      {"r4",
       "module r4(input logic [3:0] a, output logic [3:0] y);\n"
       "  function automatic logic [3:0] f(input logic [3:0] x);\n"
       "    begin : b logic [3:0] t; t = x; return t; end\n"
       "  endfunction\n"
       "  assign y = f(a);\n"
       "endmodule\n"},
      {"r5",
       "module r5(input logic [3:0] a, output logic [3:0] y);\n"
       "  always_comb begin : b static logic [3:0] t = a; y = t; end\n"
       "endmodule\n"},
      {"r6",
       "module r6(input logic a, output logic y);\n"
       "  always_comb begin : b logic v_y; v_y = a; y = v_y; end\n"
       "endmodule\n"},
      {"r7",
       "module r7(input logic a, output logic y);\n"
       "  always_comb begin : b logic sv_u; sv_u = a; y = sv_u; end\n"
       "endmodule\n"},
      {"r8",
       "module r8(input logic [1:0] s, input logic [3:0] a, output logic "
       "[3:0] y);\n"
       "  always_comb\n"
       "    case (s)\n"
       "      0: begin automatic logic [3:0] i; i = a; y = i; end\n"
       "      default: begin automatic logic [3:0] i; i = ~a; y = i; end\n"
       "    endcase\n"
       "endmodule\n"},
      {"r9",
       "module r9 #(parameter int N = 3)(input logic [3:0] a, output logic "
       "[3:0] y);\n"
       "  always_comb begin : b logic [3:0] N; N = a; y = N; end\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           "r1.sv:2:47:" + no +
               "non-blocking assignment to a variable of a block",
           "r2.sv:2:31:" + no +
               "variable of a block of the name of another object: y",
           "r3.sv:3:29:" + no + "variable of a block that is not of bits: s",
           "r4.sv:3:27:" + no + "variable of a block of a function or a task",
           "r5.sv:2:48:" + no +
               "initializer of a static variable of a block that reads a "
               "signal",
           "r6.sv:2:31:" + no +
               "variable of a block of the name of another object: v_y",
           "r7.sv:2:31:" + no +
               "variable of a block of the name of another object: sv_u",
           "r8.sv:5:44:" + no +
               "variable of a block of the name of another object: i",
           "r9.sv:2:37:" + no +
               "variable of a block of the name of another object: N",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9"})
    EXPECT_FALSE(fs::exists(d / "out" / (std::string(f) + ".vhd"))) << f;
  const std::string vhd = readFile(d / "out" / "nb.vhd");
  for (const char* x : {
           "  process (all)\n    variable t : std_logic_vector(3 downto 0);\n",
           "    t := std_logic_vector(",
           "    v_y := std_logic_vector(resize(resize(sv_u(t), ",
           "    variable w : std_logic_vector(3 downto 0);\n"
           "    variable e : std_logic_vector(3 downto 0);\n",
           "    w := std_logic_vector(resize(resize(sv_u(a), ",
           "    e := (others => 'X');\n",
           "  process (clk)\n    variable u : std_logic_vector(3 downto 0) "
           ":= std_logic_vector(",
           "      u := std_logic_vector(",
           "      q <= std_logic_vector(resize(resize(sv_u(u), ",
       })
    EXPECT_NE(vhd.find(x), std::string::npos) << x << "\n" << vhd << log;
}

// The functions of a package: a VHDL package of its name, in its file,
// with the parameters they read as constants; of `$unit`, a package
// `<file>_unit`.  A call is qualified (`work.pa.mix`), an imported one too;
// a file calling another's `$unit` function is analysed after it.
TEST(Translator, PackageFunctions) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"pa",
       "package pa;\n"
       "  localparam int K = 3;\n"
       "  localparam logic [3:0] M = 4'hA;\n"
       "  parameter int W = K + 1;\n"
       "  function automatic logic [W-1:0] addk(input logic [W-1:0] x);\n"
       "    return x + K;\n"
       "  endfunction\n"
       "  function logic [3:0] mix(input logic [3:0] x);\n"
       "    logic [3:0] t;\n"
       "    t = x ^ M;\n"
       "    return t;\n"
       "  endfunction\n"
       "  function automatic logic [7:0] unused(input logic [7:0] x);\n"
       "    return {x[3:0], x[7:4]};\n"
       "  endfunction\n"
       "endpackage\n"},
      {"pb",
       "package pb;\n"
       "  function automatic logic [3:0] twice(input logic [3:0] x);\n"
       "    return pa::addk(pa::addk(x));\n"
       "  endfunction\n"
       "endpackage\n"},
      {"ua",
       "function automatic logic [3:0] negu(input logic [3:0] x);\n"
       "  return ~x;\n"
       "endfunction\n"},
      {"top",
       "module top(input logic [3:0] a, output logic [3:0] y, output logic "
       "[3:0] z,\n"
       "           output logic [3:0] q);\n"
       "  import pa::*;\n"
       "  assign y = mix(a);\n"
       "  assign z = pb::twice(a);\n"
       "  assign q = negu(a);\n"
       "endmodule\n"},
      {"cy1",
       "function automatic logic f1(input logic x);\n"
       "  return ~x;\n"
       "endfunction\n"
       "module c1(input logic a, output logic y);\n"
       "  assign y = f2(a);\n"
       "endmodule\n"},
      {"cy2",
       "function automatic logic f2(input logic x);\n"
       "  return x;\n"
       "endfunction\n"
       "module c2(input logic a, output logic y);\n"
       "  assign y = f1(a);\n"
       "endmodule\n"},
      {"cl",
       "package clm;\n"
       "  function automatic logic g(input logic x);\n"
       "    return x;\n"
       "  endfunction\n"
       "endpackage\n"
       "module clm(input logic a, output logic y);\n"
       "  assign y = a;\n"
       "endmodule\n"
       "module cluse(input logic a, output logic y);\n"
       "  assign y = clm::g(a);\n"
       "endmodule\n"},
  };
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
  }
  std::string log;
  // top.sv first: ua.vhd, of the `$unit` function it calls, is listed
  // before it.
  run(d, "-parse -sv2vhd -o out top.sv pa.sv pb.sv ua.sv", log);
  log = generic(log);
  EXPECT_EQ(log.find("Cannot translate"), std::string::npos) << log;
  EXPECT_EQ(readFile(d / "out" / "translated.f"),
            "sv2vhd_pkg.vhd\npa.vhd\npb.vhd\nua.vhd\ntop.vhd\n");
  const std::string pa = readFile(d / "out" / "pa.vhd");
  // Its parameters, constants in source order.
  const std::string consts =
      "package pa is\n  constant K : integer := 3;\n"
      "  constant M : std_logic_vector(3 downto 0) := \"1010\";\n"
      "  constant W : integer := (K + 1);\n";
  EXPECT_NE(pa.find(consts), std::string::npos) << pa;
  for (const char* x : {
           "  subtype addk_x_t is std_logic_vector((W - 1) downto 0);\n",
           "  function mix(mix_x : mix_x_t) return mix_res_t;\n",
           // Called by no module: translated all the same.
           "  function unused(unused_x : unused_x_t) return unused_res_t;\n",
           "end package pa;\n\npackage body pa is\n",
           "sv_intu(K, ",
           "resize(sv_u(M), ",
       })
    EXPECT_NE(pa.find(x), std::string::npos) << x << "\n" << pa;
  // Of another package: qualified, its subtypes too.
  EXPECT_NE(readFile(d / "out" / "pb.vhd")
                .find("work.pa.addk(std_logic_vector(resize(resize(sv_u("
                      "work.pa.addk(std_logic_vector(resize(resize(sv_u("
                      "twice_x), maximum(work.pa.addk_x_t'length, 4)), "
                      "work.pa.addk_x_t'length)))), "),
            std::string::npos);
  EXPECT_NE(readFile(d / "out" / "ua.vhd")
                .find("package ua_unit is\n  subtype negu_res_t"),
            std::string::npos);
  const std::string top = readFile(d / "out" / "top.vhd");
  for (const char* x :
       {"sv_u(work.pa.mix(", "sv_u(work.pb.twice(", "sv_u(work.ua_unit.negu("})
    EXPECT_NE(top.find(x), std::string::npos) << x << "\n" << top;
  // Two files that call each other's `$unit` functions; a package of the
  // name of a module.
  run(d, "-parse -sv2vhd -o out2 cy1.sv cy2.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("cy1.sv Cannot translate into the target language: "
                     "files that depend on each other (by an instance or a "
                     "call of a function declared outside a module): no "
                     "order of analysis"),
            std::string::npos)
      << log;
  run(d, "-parse -sv2vhd -o out3 cl.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("cl.sv:1:1: Cannot translate into the target language: "
                     "package of the name of a module: clm"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out3" / "cl.vhd"));
  // A function that cannot be translated: left out, a comment where it
  // was; of a package of no other function, the comment alone.  A
  // function writing its input argument (a VHDL constant): refused.
  {
    std::ofstream f(d / "pd.sv");
    f << "package pd;\n"
         "  function automatic string nm(input logic x);\n"
         "    return \"x\";\n"
         "  endfunction\n"
         "  function automatic logic inv(input logic x);\n"
         "    return ~x;\n"
         "  endfunction\n"
         "endpackage\n"
         "package pe;\n"
         "  function automatic string nm2(input logic x);\n"
         "    return \"y\";\n"
         "  endfunction\n"
         "endpackage\n"
         "module mpd(input logic a, output logic y);\n"
         "  assign y = pd::inv(a);\n"
         "endmodule\n";
    std::ofstream g(d / "wa.sv");
    g << "module wa(input logic [1:0] a, output logic [1:0] y);\n"
         "  function logic [1:0] f(logic [1:0] c, n);\n"
         "    c = n;\n"
         "    return c;\n"
         "  endfunction\n"
         "  assign y = f(a, a);\n"
         "endmodule\n";
  }
  run(d, "-parse -sv2vhd -o out4 pd.sv wa.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("pd.sv:2:3: Left out of the translation: function nm "
                     "not translated (function result that is not of "
                     "bits): a call of it is refused"),
            std::string::npos)
      << log;
  EXPECT_NE(log.find("wa.sv:2:38: Cannot translate into the target "
                     "language: assignment to an input argument of a "
                     "function: c"),
            std::string::npos)
      << log;
  const std::string pd = readFile(d / "out4" / "pd.vhd");
  EXPECT_NE(pd.find("package body pd is\n  -- sv2vhd: function nm not "
                    "translated (function result that is not of bits) at "
                    "pd.sv:2\n  function inv("),
            std::string::npos)
      << pd;
  EXPECT_NE(pd.find("\n-- sv2vhd: function nm2 not translated (function "
                    "result that is not of bits) at pd.sv:10\n"),
            std::string::npos)
      << pd;
}

// The definition of an interface leaves out the initial values of its
// members; its elaborated instances hold them.  A member of one is
// refused, not translated without it.
TEST(Translator, InterfaceMemberInitialValue) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "ii.sv");
    f << "interface ii_if;\n"
         "  logic [9:0] start_addr = '1;\n"
         "endinterface\n"
         "module ii(output logic [9:0] o);\n"
         "  ii_if u();\n"
         "  assign o = u.start_addr;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out ii.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("ii.sv:5:9: Cannot translate into the target language: "
                     "interface member with an initial value: "
                     "ii_if.start_addr"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "ii.vhd"));
}

// A member of an interface of a packed structure, union or enumeration
// type is a vector of its bits, as in a module: a field `m.req.inr.v` the
// slice at its offset.  Writers of disjoint static bits (a process, a
// continuous assignment) share it: the process writes back only its own
// bits, since a VHDL driver of a static slice drives only those.  Of the
// same bits, or of a dynamic select, they are refused by name.
TEST(Translator, InterfaceStructMembers) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"sa",
       "package sp_e;\n"
       "  typedef enum logic [1:0] {IDLE, RUN, DONE} st_t;\n"
       "endpackage\n"
       "interface sif;\n"
       "  typedef struct packed { logic [1:0] k; logic [3:0] v; } in_t;\n"
       "  typedef struct packed { logic wen; in_t inr; logic [7:0] wdt; } "
       "req_t;\n"
       "  req_t req;\n"
       "  sp_e::st_t st;\n"
       "  modport man (output req, output st);\n"
       "  modport sub (input req, input st);\n"
       "endinterface\n"},
      {"sb",
       "module sb (sif.man m, input logic a, input logic [7:0] d);\n"
       "  always_comb begin\n"
       "    m.req.wen = a;\n"
       "    m.req.inr.k = 2'b10;\n"
       "  end\n"
       "  assign m.req.inr.v[3:0] = d[3:0];\n"
       "  assign m.req.wdt = d;\n"
       "  assign m.st = a ? sp_e::RUN : sp_e::IDLE;\n"
       "endmodule\n"},
      {"sc",
       "module sc (sif.sub s, output logic [14:0] all, output logic [3:0] v, "
       "output logic [1:0] st);\n"
       "  assign all = s.req;\n"
       "  assign v = s.req.inr.v;\n"
       "  assign st = s.st;\n"
       "endmodule\n"},
      {"sd",
       "module sd (input logic a, input logic [7:0] d, output logic [14:0] "
       "all, output logic [3:0] v, output logic [1:0] st);\n"
       "  sif u();\n"
       "  sb w (.m(u), .a(a), .d(d));\n"
       "  sc r (.s(u), .all(all), .v(v), .st(st));\n"
       "endmodule\n"},
      {"se",
       "module se(input logic [2:0] i, input logic a, output logic [7:0] o);\n"
       "  always_comb o[i] = a;\n"
       "  assign o[7] = 1'b0;\n"
       "endmodule\n"},
      {"sf",
       "module sf(input logic a, output logic [7:0] o);\n"
       "  always_comb o[3:0] = {4{a}};\n"
       "  assign o[7:3] = 5'b0;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string no = " Cannot translate into the target language: ";
  for (const std::string& x : {
           "se.sv:2:3:" + no +
               "signal of several writers, one of them of bits that are not "
               "static (all of it, or a select of a dynamic index): o",
           "sf.sv:2:3:" + no + "signal of two writers of the same bits: o",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  EXPECT_FALSE(fs::exists(d / "out" / "se.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "sf.vhd"));
  const std::string sb = readFile(d / "out" / "sb.vhd");
  for (const char* x : {
           "    m_req : out std_logic_vector(14 downto 0);\n"
           "    m_st : out std_logic_vector(1 downto 0);\n",
           "  m_req(11 downto 8) <= std_logic_vector(sv_u(d(3 downto 0)));\n",
           "  m_req(7 downto 0) <= ",
           "    v_m_req(14) := sv_bit(sv_u(a));\n"
           "    v_m_req(13 downto 12) := std_logic_vector(unsigned'(\"10\"));\n"
           "    m_req(14 downto 12) <= v_m_req(14 downto 12);\n",
       })
    EXPECT_NE(sb.find(x), std::string::npos) << x << "\n" << sb << log;
  const std::string sc = readFile(d / "out" / "sc.vhd");
  EXPECT_NE(sc.find("resize(sv_u(s_req(11 downto 8)), maximum(v'length, 4))"),
            std::string::npos)
      << sc;
  const std::string sd = readFile(d / "out" / "sd.vhd");
  EXPECT_NE(sd.find("  signal u_req : std_logic_vector(14 downto 0);\n"),
            std::string::npos)
      << sd;
}

// A port of a packed structure type is connected as a vector of its bits;
// of a signed one, refused.
TEST(Translator, StructPortConnection) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"sg",
       "package sp_p;\n"
       "  typedef struct packed { logic [4:0] opc; logic [2:0] fn3; } d_t;\n"
       "  typedef struct packed signed { logic [3:0] a; } sg_t;\n"
       "endpackage\n"
       "module spc(input sp_p::d_t d, output logic [2:0] f, output sp_p::d_t "
       "q);\n"
       "  assign f = d.fn3;\n"
       "  assign q = d;\n"
       "endmodule\n"
       "module sp(input logic [7:0] x, output logic [2:0] f, output logic "
       "[7:0] y);\n"
       "  sp_p::d_t dd, qq;\n"
       "  assign dd = x;\n"
       "  spc u(.d(dd), .f(f), .q(qq));\n"
       "  assign y = qq;\n"
       "endmodule\n"},
      {"sh",
       "module sgc(input sp_p::sg_t a, output logic [3:0] o);\n"
       "  assign o = a;\n"
       "endmodule\n"
       "module sg(input logic [3:0] x, output logic [3:0] o);\n"
       "  sgc u(.a(x), .o(o));\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  EXPECT_NE(log.find("sh.sv:1:29: Cannot translate into the target language: "
                     "signed type"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "sh.vhd"));
  const std::string sg = readFile(d / "out" / "sg.vhd");
  for (const char* x : {
           "    d : in std_logic_vector(7 downto 0);\n",
           "    q : out std_logic_vector(7 downto 0));\n",
           "      d => dd,\n      f => f,\n      q => qq);\n",
       })
    EXPECT_NE(sg.find(x), std::string::npos) << x << "\n" << sg << log;
}

TEST(Translator, UnitOrderInFile) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "t.sv");
    f << "module top(input logic a, b, output logic y, z);\n"
         "  mid u0(.a(a), .y(y));\n"
         "  leaf u1(.a(b), .y(z));\n"
         "endmodule\n"
         "module mid(input logic a, output logic y);\n"
         "  leaf u(.a(a), .y(y));\n"
         "endmodule\n"
         "module leaf(input logic a, output logic y);\n"
         "  assign y = ~a;\n"
         "endmodule\n"
         "module other(input logic a, output logic y);\n"
         "  assign y = a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out t.sv", log);
  const std::string vhd = readFile(d / "out" / "t.vhd");
  const size_t leaf = vhd.find("entity leaf is");
  const size_t mid = vhd.find("entity mid is");
  const size_t top = vhd.find("entity top is");
  const size_t other = vhd.find("entity other is");
  ASSERT_NE(leaf, std::string::npos) << vhd << log;
  ASSERT_NE(mid, std::string::npos) << vhd << log;
  ASSERT_NE(top, std::string::npos) << vhd << log;
  ASSERT_NE(other, std::string::npos) << vhd << log;
  EXPECT_LT(leaf, mid);
  EXPECT_LT(mid, top);
  EXPECT_LT(top, other);
}
// The nets of generate blocks: a declaration the definition drops is taken
// from the elaborated scopes; a whole name a continuous assignment of the
// block writes, declared nowhere, is an implicit 1-bit net.
TEST(Translator, GenerateBlockNets) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"gn",
       "module gn(input [3:0] a, b, output [3:0] y, output z);\n"
       "  for (genvar i = 0; i < 4; i++) begin : g\n"
       "    wire t;\n"
       "    wire [1:0] u;\n"
       "    assign t = a[i] & b[i];\n"
       "    assign u = {t, a[i]};\n"
       "    assign y[i] = ^u;\n"
       "  end\n"
       "  if (1) begin : h\n"
       "    assign v = a[0] | b[0];\n"
       "    assign z = v;\n"
       "  end\n"
       "endmodule\n"},
      {"gu",
       "module gu(input a, output y);\n"
       "  if (1) begin\n"
       "    assign v = a;\n"
       "  end\n"
       "  assign y = a;\n"
       "endmodule\n"},
      {"gp",
       "module gp #(parameter W = 4) (input [W-1:0] a, output [W-1:0] y);\n"
       "  if (1) begin : h\n"
       "    wire [W-1:0] t;\n"
       "    wire [W-1:0] unused;\n"
       "    assign t = a;\n"
       "    assign y = t;\n"
       "  end\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string gn = readFile(d / "out" / "gn.vhd");
  for (const char* x : {
           "  g : for sv_g_i in 0 to 4 - 1 generate\n"
           "    signal t : std_logic;\n"
           "    signal u : std_logic_vector(1 downto 0);\n"
           "  begin\n",
           "  h : if (1 /= 0) generate\n    signal v : std_logic;\n  begin\n",
       })
    EXPECT_NE(gn.find(x), std::string::npos) << x << "\n" << gn << log;
  for (const char* x : {
           "gu.sv:3:12: Cannot translate into the target language: net of a "
           "generate block of no name (its declaration is not in the "
           "definition): v",
           "gp.sv:5:12: Cannot translate into the target language: generate "
           "block net of a type that names a parameter, a genvar or a type "
           "(its scopes hold its values): t",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"gu.vhd", "gp.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
  // The `default_nettype before the module in its file: gv's is wire.
  const fs::path d2 = scratch();
  {
    std::ofstream f(d2 / "gw.sv");
    f << "module gv(input a, output y);\n"
         "  if (1) begin : h\n"
         "    assign v = a;\n"
         "    assign y = v;\n"
         "  end\n"
         "endmodule\n"
         "`default_nettype tri\n"
         "module gw(input a, output y);\n"
         "  if (1) begin : h\n"
         "    assign v = a;\n"
         "    assign y = v;\n"
         "  end\n"
         "endmodule\n"
         "`default_nettype wire\n";
  }
  log.clear();
  run(d2, "-parse -sv2vhd -o out gw.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("gw.sv:10:12: Cannot translate into the target "
                     "language: implicit net under `default_nettype tri: v"),
            std::string::npos)
      << log;
  EXPECT_EQ(log.find("gw.sv:3:12: Cannot"), std::string::npos) << log;
}

// A select of a loop variable, a genvar or an integer parameter: the bits of
// its 32-bit value.
TEST(Translator, IntegerSelects) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"is",
       "module is #(parameter P = 21, parameter int Q = -3)\n"
       "  (input clk, input [3:0] s, output logic [2:0] l, output [4:0] y,\n"
       "   output [3:0] z, output b, output [3:0] g);\n"
       "  integer i;\n"
       "  always @(posedge clk)\n"
       "    for (i = 0; i < 4; i = i + 1)\n"
       "      if (s[i]) l <= i[2:0];\n"
       "  assign y = P[4:0];\n"
       "  assign z = Q[3:0];\n"
       "  assign b = Q[s];\n"
       "  for (genvar k = 0; k < 4; k++) begin : gk\n"
       "    assign g[k] = ^k[1:0];\n"
       "  end\n"
       "endmodule\n"},
      {"iv",
       "module iv #(parameter [3:0] M = 4'h5) (output [1:0] y);\n"
       "  assign y = M[1:0];\n"
       "endmodule\n"},
      {"io",
       "module ioc #(parameter P = 16) (output [3:0] y);\n"
       "  assign y = P[3:0];\n"
       "endmodule\n"
       "module io(output [3:0] y);\n"
       "  ioc #(.P(4'd3)) u(.y(y));\n"
       "endmodule\n"},
      {"ib",
       "module ib(input clk, output logic [3:0] y);\n"
       "  always @(posedge clk)\n"
       "    for (int i = 0; i < 2; i++) y <= i[33:30];\n"
       "endmodule\n"},
      {"ia",
       "module ia(input clk, output logic [3:0] y);\n"
       "  always @(posedge clk)\n"
       "    for (int i = 0; i < 2; i++) y <= i[0:3];\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string is = readFile(d / "out" / "is.vhd");
  for (const char* x : {
           "sv_int(sv_loop1, 32)(2 downto 0)",
           "sv_int(P, 32)(4 downto 0)",
           "sv_int(Q, 32)(3 downto 0)",
           "sv_bitsel(std_logic_vector(sv_int(Q, 32)), ",
           "sv_int(sv_gk_i, 32)(1 downto 0)",
       })
    EXPECT_NE(is.find(x), std::string::npos) << x << "\n" << is << log;
  for (const char* x : {
           "io.sv:2:14: Cannot translate into the target language: select of "
           "a parameter of no type that an instance sets to a sized value: P",
           "ib.sv:3:38: Cannot translate into the target language: part "
           "select of an integer beyond its 32 bits",
           "ia.sv:3:38: Cannot translate into the target language: part "
           "select of an integer against its direction ([31:0])",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  // A parameter of a range is a vector: its select is a slice.
  EXPECT_NE(readFile(d / "out" / "iv.vhd").find("sv_u(M(1 downto 0))"),
            std::string::npos)
      << log;
  for (const char* f : {"io.vhd", "ib.vhd", "ia.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
}

// `parameter [3:0] M` (a range and no type) is a vector of its range
// (IEEE 1800-2017 6.20.2), of an int_typespec of that range in the model:
// `{2{M}}` is 8'h55, not the replication of a 32-bit integer.  An
// instance's override is a literal of the range.
TEST(Translator, RangedUntypedParameter) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"rm",
       "module rmc #(parameter [3:0] M = 4'h5) (output [7:0] z);\n"
       "  assign z = {2{M}};\n"
       "endmodule\n"
       "module rm(output [7:0] a, b);\n"
       "  rmc u1(.z(a));\n"
       "  rmc #(.M(4'hA)) u2(.z(b));\n"
       "endmodule\n"},
      {"rs",
       "module rs(output [7:0] z, w);\n"
       "  parameter signed [3:0] S = 4'sh5;\n"
       "  localparam signed [3:0] N = -4'sd3;\n"
       "  localparam [1:0] E = 1'sb1;\n"
       "  assign z = S;\n"
       "  assign w = {N, E, E};\n"
       "endmodule\n"},
      {"rw",
       "module rw #(parameter W = 4, parameter [W-1:0] V = 1)\n"
       "  (output [7:0] z);\n"
       "  assign z = V;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string rm = readFile(d / "out" / "rm.vhd");
  for (const char* x : {
           "    M : std_logic_vector(3 downto 0) := \"0101\");\n",
           "((sv_u(M)) & (sv_u(M))), maximum(z'length, (2 * (M'length)))",
           "      M => \"1010\")\n",
       })
    EXPECT_NE(rm.find(x), std::string::npos) << x << "\n" << rm << log;
  // A signed range: a signed vector, sign-extended (`-4'sd3` is "1101");
  // a signed literal narrower than the range is sign-extended to it.
  const std::string rs = readFile(d / "out" / "rs.vhd");
  for (const char* x : {
           "    S : std_logic_vector(3 downto 0) := \"0101\");\n",
           "  constant N : std_logic_vector(3 downto 0) := \"1101\";\n",
           "  constant E : std_logic_vector(1 downto 0) := \"11\";\n",
           "resize(signed(sv_u(S)), maximum(z'length, S'length))",
       })
    EXPECT_NE(rs.find(x), std::string::npos) << x << "\n" << rs << log;
  EXPECT_NE(log.find("rw.sv:1:48: Cannot translate into the target language: "
                     "parameter whose width is a parameter"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "rw.vhd"));
}

// A select of a vector parameter of a package (`pk::T[i]`, unbound in the
// model) or a reference to one (`pk::U`, bound to it) is of a constant of
// the architecture, `pk_T`, of its value.  A parameter of more than one
// packed dimension is one vector of all its bits, of a pattern or a
// concatenation of literals.
TEST(Translator, PackageParameterSelects) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"ps",
       "package pk;\n"
       "  localparam logic [15:0] T = 16'hA53C;\n"
       "  localparam logic [1:0][7:0] U = {8'hA5, 8'h3C};\n"
       "  localparam logic signed [7:0] S = -8'sd3;\n"
       "endpackage\n"
       "module ps(input [3:0] i, output [7:0] a, b, c, output [15:0] e);\n"
       "  localparam bit [1:0][3:0] L = '{4'h1, 4'h2};\n"
       "  assign a = pk::T[i +: 8];\n"
       "  assign b = pk::U[1];\n"
       "  assign c = {pk::U[i[0]][3:0], L[0]};\n"
       "  assign e = pk::U;\n"
       "endmodule\n"},
      {"pg",
       "module pg(input [2:0] i, output z);\n"
       "  assign z = pk::S[i];\n"
       "endmodule\n"},
      {"pw",
       "module pw #(parameter W = 4, parameter logic [1:0][W-1:0] V = 0)\n"
       "  (output [7:0] z);\n"
       "  assign z = V;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string ps = readFile(d / "out" / "ps.vhd");
  for (const char* x : {
           "  constant L : std_logic_vector(7 downto 0) := \"00010010\";\n",
           "  constant pk_T : std_logic_vector(15 downto 0) := "
           "\"1010010100111100\";\n",
           "  constant pk_U : std_logic_vector(15 downto 0) := "
           "\"1010010100111100\";\n",
           "sv_u(pk_U(15 downto 8))",
           "sv_u(L(3 downto 0))",
           "resize(sv_u(pk_U), maximum(e'length, pk_U'length))",
       })
    EXPECT_NE(ps.find(x), std::string::npos) << x << "\n" << ps << log;
  for (const char* x : {
           "pg.sv:2:20: Cannot translate into the target language: select of "
           "a signed package parameter: pk::S",
           "pw.sv:1:59: Cannot translate into the target language: parameter "
           "whose width is a parameter",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  EXPECT_FALSE(fs::exists(d / "out" / "pg.vhd"));
  EXPECT_FALSE(fs::exists(d / "out" / "pw.vhd"));
}

// In a module with parameters, an instance's override is the definition's
// expression of the module's generics (`.D(N + 1)`), so that the entity
// stays generic over them: never one instance's value.  A connection's
// widths are checked at each instance of the module.
TEST(Translator, ParameterOverrideExpressions) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"oa",
       "module oc #(parameter int D = 2, parameter logic [3:0] V = 4'h1)\n"
       "  (input [D-1:0] i, output [D-1:0] y, output [3:0] q);\n"
       "  assign y = ~i;\n"
       "  assign q = V;\n"
       "endmodule\n"
       "module ob #(parameter int N = 3, parameter logic [1:0] X = 2'b01)\n"
       "  (input [N:0] a, output [N:0] b, output [3:0] v, w, output [6:0] z);\n"
       "  oc #(.D(N + 1), .V({~X, X})) u1(.i(a), .y(b), .q(v));\n"
       "  oc #(.D(7)) u2(.i(7'h0), .y(z), .q(w));\n"
       "endmodule\n"
       "module oa(input [3:0] a, input [9:0] e, output [3:0] b, v, w, v2, w2,\n"
       "          output [9:0] f, output [6:0] z, z2);\n"
       "  ob u(.a(a), .b(b), .v(v), .w(w), .z(z));\n"
       "  ob #(.N(9), .X(2'b10)) x(.a(e), .b(f), .v(v2), .w(w2), .z(z2));\n"
       "endmodule\n"},
      {"ow",
       "module owc #(parameter int D = 2) (output [D-1:0] y);\n"
       "  assign y = '1;\n"
       "endmodule\n"
       "module owp #(parameter int N = 3) (output [3:0] q);\n"
       "  owc #(.D(N + 1)) u(.y(q));\n"
       "endmodule\n"
       "module ow(output [3:0] a, output [3:0] b);\n"
       "  owp u(.q(a));\n"
       "  owp #(.N(5)) v(.q(b));\n"
       "endmodule\n"
       "module owq #(parameter int N = 3) (output [N:0] q);\n"
       "  owc #(.D(4)) u(.y(q));\n"
       "endmodule\n"
       "module owt(output [3:0] a, output [5:0] b);\n"
       "  owq u(.q(a));\n"
       "  owq #(.N(5)) v(.q(b));\n"
       "endmodule\n"},
      {"ou",
       "module ouc #(parameter P = 4'h3) (output [3:0] y);\n"
       "  assign y = P;\n"
       "endmodule\n"
       "module ou #(parameter logic [3:0] K = 4'h1) (output [3:0] y);\n"
       "  ouc #(.P(K)) u(.y(y));\n"
       "endmodule\n"},
      {"od",
       "module odc #(parameter int D = 2) (output [7:0] y);\n"
       "  assign y = D;\n"
       "endmodule\n"
       "module od #(parameter int N = 3) (output [7:0] y);\n"
       "  odc u(.y(y));\n"
       "  defparam u.D = N * 2;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string oa = readFile(d / "out" / "oa.vhd");
  for (const char* x : {
           "      D => (N + 1),\n",
           "      V => std_logic_vector(resize(resize(((not sv_u(X)) & "
           "sv_u(X)), maximum(4, (X'length + X'length))), 4)))\n",
           "      D => 7)\n",
           "      N => 9,\n      X => \"10\")\n",
       })
    EXPECT_NE(oa.find(x), std::string::npos) << x << "\n" << oa << log;
  for (const char* x : {
           // q is of 4 bits, y of N + 1: 6 at v.
           "ow.sv:5:22: Cannot translate into the target language: "
           "connection of another width",
           // q is of N + 1 bits, y of 4: 6 at v.
           "ow.sv:12:18: Cannot translate into the target language: "
           "connection of another width",
           "ou.sv:5:16: Cannot translate into the target language: override "
           "of a parameter of no type by an expression of parameters: P",
           "od.sv:5:7: Cannot translate into the target language: parameter "
           "whose value at an instance the definition does not hold (a "
           "defparam, a default of other parameters): D",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"ow.vhd", "ou.vhd", "od.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
}

// A hierarchical reference is translated where it is a signal or a port:
// a net of a generate block that the module names by its path
// (`gb[1].x`) is an array signal of the architecture, of the block's
// alias of its element; an object of an instance that is not a port
// (`u.r`) is an output port of its entity, `sv_xmr_r`, connected to a
// signal of the module.  Any other is refused by what it names.
TEST(Translator, HierarchicalReferences) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"g1",
       "module g1(input [1:0] a, output [3:0] o, output p);\n"
       "  genvar i;\n"
       "  for (i = 0; i < 2; i = i + 1) begin : gb\n"
       "    wire x;\n"
       "    assign x = ~a[i];\n"
       "  end\n"
       "  if (1) begin : nb\n"
       "    wire [1:0] y;\n"
       "    assign y = a;\n"
       "  end\n"
       "  assign o = {gb[1].x, gb[0].x, nb.y};\n"
       "  assign p = gb[0].x;\n"
       "endmodule\n"},
      {"hx",
       "module hxc(input [3:0] a, output [3:0] y);\n"
       "  wire [3:0] t = ~a;\n"
       "  logic r;\n"
       "  assign r = ^a;\n"
       "  assign y = t;\n"
       "endmodule\n"
       "module hx(input [3:0] a, output [3:0] y, z, output p, q);\n"
       "  hxc u(.a(a), .y(y));\n"
       "  hxc v(.a(~a), .y(z));\n"
       "  assign p = u.r;\n"
       "  assign q = v.r ^ u.t == 4'h0;\n"
       "endmodule\n"},
      {"hw",
       "module hwc(input a, output y);\n"
       "  logic f;\n"
       "  assign y = a ^ f;\n"
       "endmodule\n"
       "module hw(input a, output y);\n"
       "  hwc u(.a(a), .y(y));\n"
       "  assign u.f = 1'b1;\n"
       "endmodule\n"},
      {"hu",
       "module hu(input a, output y);\n"
       "  assign y = hu.a;\n"
       "endmodule\n"},
      {"hg",
       "module hg(input [1:0] a, output y);\n"
       "  genvar i;\n"
       "  for (i = 0; i < 2; i++) begin : gb\n"
       "    wire x;\n"
       "    assign x = a[i];\n"
       "    if (i == 1) begin : in\n"
       "      wire w;\n"
       "      assign w = gb[0].x;\n"
       "    end\n"
       "  end\n"
       "  assign y = gb[1].x;\n"
       "endmodule\n"},
      {"hs",
       "module hsc(input [3:0] a, output [3:0] y);\n"
       "  wire [3:0] t = ~a;\n"
       "  assign y = t;\n"
       "endmodule\n"
       "module hs(input [3:0] a, output [3:0] y, output q);\n"
       "  hsc u(.a(a), .y(y));\n"
       "  assign q = u.t[0];\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string g1 = readFile(d / "out" / "g1.vhd");
  for (const char* x : {
           "  type sv_g_gb_x_t is array (0 to 2 - 1) of std_logic;\n",
           "  signal sv_g_gb_x : sv_g_gb_x_t;\n",
           "  signal sv_g_nb_y : std_logic_vector(1 downto 0);\n",
           "(sv_u(sv_g_gb_x(1)) & sv_u(sv_g_gb_x(0)) & sv_u(sv_g_nb_y))",
           "    alias x : std_logic is sv_g_gb_x(sv_gb_i);\n",
           "    alias y : std_logic_vector(1 downto 0) is sv_g_nb_y;\n",
       })
    EXPECT_NE(g1.find(x), std::string::npos) << x << "\n" << g1 << log;
  const std::string hx = readFile(d / "out" / "hx.vhd");
  for (const char* x : {
           "    sv_xmr_r : out std_logic;\n",
           "    sv_xmr_t : out std_logic_vector(3 downto 0));\n",
           "  sv_xmr_r <= r;\n",
           "  signal sv_x_u_r : std_logic;\n",
           "  p <= sv_bit(sv_u(sv_x_u_r));\n",
           "      sv_xmr_r => sv_x_u_r,\n      sv_xmr_t => sv_x_u_t);\n",
           "      sv_xmr_r => sv_x_v_r);\n",
       })
    EXPECT_NE(hx.find(x), std::string::npos) << x << "\n" << hx << log;
  for (const char* x : {
           "hw.sv:7:10: Cannot translate into the target language: "
           "assignment to an object of an instance by its path: u.f",
           "hu.sv:2:14: Cannot translate into the target language: upward "
           "or absolute hierarchical reference: hu.a",
           "hg.sv:8:18: Cannot translate into the target language: "
           "hierarchical reference to a net of a generate block from a "
           "generate block: gb[0].x",
           "hs.sv:7:14: Cannot translate into the target language: "
           "hierarchical reference into an instance: u.t[0]",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"hw.vhd", "hu.vhd", "hg.vhd", "hs.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
}

// An instance in a generate block: its generics of the loops'
// parameters and the module's, checked at each scope's elaborated
// instance; of the branches of an if, the instances where each holds.
TEST(Translator, GenerateInstances) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"gl",
       "module glc #(parameter int K = 0, parameter int D = 2)\n"
       "  (input [D-1:0] i, output y);\n"
       "  assign y = i[K % D];\n"
       "endmodule\n"
       "module gl #(parameter int N = 2)\n"
       "  (input [7:0] a, output [N-1:0] y, output z);\n"
       "  genvar k;\n"
       "  for (k = 0; k < N; k++) begin : gb\n"
       "    glc #(.K(k + 1)) u(.i(a[1:0]), .y(y[k]));\n"
       "  end\n"
       "  if (N > 1) begin : two\n"
       "    glc #(.D(N)) w(.i(a[N-1:0]), .y(z));\n"
       "  end else begin : one\n"
       "    assign z = 1'b0;\n"
       "  end\n"
       "endmodule\n"},
      {"gb",
       "module gbc #(parameter int W = 1) (input [W-1:0] i, output y);\n"
       "  assign y = &i;\n"
       "endmodule\n"
       "module gbm #(parameter int N = 2) (input [3:0] a, output y);\n"
       "  if (N > 1) gbc #(.W(N)) u(.i(a[N-1:0]), .y(y));\n"
       "  else gbc #(.W(N + 1)) u(.i(a[N:0]), .y(y));\n"
       "endmodule\n"
       "module gb(input [3:0] a, output y, z);\n"
       "  gbm u(.a(a), .y(y));\n"
       "  gbm #(.N(1)) v(.a(a), .y(z));\n"
       "endmodule\n"},
      {"gu",
       "module guc #(parameter int W = 1) (input [W-1:0] i, output y);\n"
       "  assign y = &i;\n"
       "endmodule\n"
       "module gu #(parameter int N = 2) (input [3:0] a, output y);\n"
       "  if (N > 1) guc #(.W(N)) u(.i(a[N-1:0]), .y(y));\n"
       "  else guc #(.W(N + 1)) u(.i(a[N:0]), .y(y));\n"
       "endmodule\n"},
      {"gn",
       "module gnc(input i, output y);\n"
       "  assign y = ~i;\n"
       "endmodule\n"
       "module gn(input [1:0] a, output [1:0] y);\n"
       "  if (1) begin\n"
       "    gnc u(.i(a[0]), .y(y[0]));\n"
       "  end\n"
       "  if (1) begin\n"
       "    gnc u(.i(a[1]), .y(y[1]));\n"
       "  end\n"
       "endmodule\n"},
      {"gp",
       "module gpc #(parameter int N = 4) (input x, output o);\n"
       "  assign o = ~x;\n"
       "endmodule\n"
       "module gp(input x, output o);\n"
       "  if (1) begin : g\n"
       "    gpc #(8) m(.x(x), .o(o));\n"
       "  end\n"
       "endmodule\n"},
      {"rg",
       "module rgc(input i, output y);\n"
       "  assign y = ~i;\n"
       "endmodule\n"
       "module rg(input a, output y);\n"
       "  generate\n"
       "    rgc u(.i(a), .y(y));\n"
       "  endgenerate\n"
       "endmodule\n"},
      {"gc",
       "module gcc(input i, output y);\n"
       "  assign y = ~i;\n"
       "endmodule\n"
       "module gc #(parameter int N = 2) (input a, output y);\n"
       "  function automatic int twice(input int x);\n"
       "    return 2 * x;\n"
       "  endfunction\n"
       "  if (twice(N) > 3) begin : g\n"
       "    gcc u(.i(a), .y(y));\n"
       "  end\n"
       "endmodule\n"},
      {"gf",
       "interface gfi;\n"
       "  logic s;\n"
       "endinterface\n"
       "module gfc(gfi b, input i);\n"
       "  assign b.s = i;\n"
       "endmodule\n"
       "module gf(input a, output y);\n"
       "  gfi bi();\n"
       "  if (1) begin : g\n"
       "    gfc u(.b(bi), .i(a));\n"
       "  end\n"
       "  assign y = bi.s;\n"
       "endmodule\n"},
      {"gj",
       "interface gji;\n"
       "  logic s;\n"
       "endinterface\n"
       "module gj(input a, output y);\n"
       "  if (1) begin : g\n"
       "    gji bi();\n"
       "    assign bi.s = a;\n"
       "  end\n"
       "  assign y = a;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string gl = readFile(d / "out" / "gl.vhd");
  for (const char* x : {
           "  gb : for sv_gb_i in 0 to N - 1 generate\n"
           "    u : entity work.glc\n"
           "      generic map (\n"
           "        K => (sv_gb_i + 1))\n"
           "      port map (\n"
           "        i => a(1 downto 0),\n"
           "        y => y(sv_gb_i));\n"
           "  end generate gb;\n",
           "  two : if (N > 1) generate\n"
           "    w : entity work.glc\n"
           "      generic map (\n"
           "        D => N)\n"
           "      port map (\n"
           "        i => a((N - 1) downto 0),\n"
           "        y => z);\n"
           "  end generate two;\n",
       })
    EXPECT_NE(gl.find(x), std::string::npos) << x << "\n" << gl << log;
  const std::string gb = readFile(d / "out" / "gb.vhd");
  for (const char* x : {
           "  sv_gen1 : if (N > 1) generate\n"
           "    u : entity work.gbc\n"
           "      generic map (\n"
           "        W => N)\n",
           "  sv_gen2 : if not (N > 1) generate\n"
           "    u : entity work.gbc\n"
           "      generic map (\n"
           "        W => (N + 1))\n"
           "      port map (\n"
           "        i => a(N downto 0),\n",
       })
    EXPECT_NE(gb.find(x), std::string::npos) << x << "\n" << gb << log;
  const std::string rg = readFile(d / "out" / "rg.vhd");
  EXPECT_NE(rg.find("architecture sv of rg is\n"
                    "begin\n"
                    "  u : entity work.rgc\n"),
            std::string::npos)
      << rg << log;
  // The entity of a module that a generate block instantiates comes
  // before the architecture.
  EXPECT_LT(gl.find("entity glc is"), gl.find("entity gl is")) << gl;
  for (const char* x : {
           "gu.sv:6:25: Cannot translate into the target language: instance "
           "in a generate block of no elaborated instance: u",
           "gn.sv:6:9: Cannot translate into the target language: instance "
           "in generate blocks of no name that are not told apart: u",
           "gc.sv:9:9: Cannot translate into the target language: instance "
           "in a generate branch of a condition whose value at an instance "
           "is not known: u",
           "gf.sv:10:9: Cannot translate into the target language: instance "
           "in a generate block of a module of an interface port: u",
           "gj.sv:6:9: Cannot translate into the target language: interface "
           "instance in a generate block: bi",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f : {"gu.vhd", "gn.vhd", "gc.vhd", "gf.vhd", "gj.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
  // A positional override in a generate block: the folded model names its
  // parameter.
  const std::string gp = readFile(d / "out" / "gp.vhd");
  EXPECT_NE(gp.find("    m : entity work.gpc\n"
                    "      generic map (\n"
                    "        N => 8)\n"),
            std::string::npos)
      << gp << log;
}

// An assignment pattern (IEEE 1800-2017 10.9) takes the packed type of
// its assignment target: of a structure, its members in order or by name
// and a default; of a packed array, its elements in order from the left
// bound or by index and a default, each element of an array of more
// dimensions; a pattern of a member or element of a pattern; a pattern in
// a branch of a conditional.  A default sets a member, a vector of one
// dimension and a bit as a whole.  Any other is refused by name.
TEST(Translator, AssignmentPatterns) {
  const fs::path d = scratch();
  const char* src[][2] = {
      {"ap",
       "module ap(input logic [3:0] a, input logic s, input logic t,\n"
       "           output logic [9:0] oa, output logic [7:0] op, output logic "
       "[23:0] op3,\n"
       "           output logic [3:0] ob, output logic [7:0] oc, output logic "
       "[0:7] od,\n"
       "           output logic [9:0] oe, output logic [7:0] of);\n"
       "  typedef struct packed { logic [1:0] u; logic v; } in_t;\n"
       "  typedef struct packed { logic [2:0] x; in_t n; logic [3:0] z; } "
       "st_t;\n"
       "  st_t sa;\n"
       "  logic [1:0][3:0] p;\n"
       "  logic [2:0][1:0][3:0] p3;\n"
       "  logic [0:3][1:0] pa;\n"
       "  assign sa = '{x: a[2:0], n: '{u: a[1:0], v: s}, default: t};\n"
       "  assign oa = sa;\n"
       "  assign p = '{default: s};\n"
       "  assign op = p;\n"
       "  assign p3 = '{1: '{default: a}, default: '{a[1:0], 4'h9}};\n"
       "  assign op3 = p3;\n"
       "  assign ob = '{default: a[1:0]};\n"
       "  assign pa = '{0: a[1:0], 2: 2'b01, default: {s, t}};\n"
       "  assign od = pa;\n"
       "  always_comb begin\n"
       "    oc = s ? '{default: 1'b1} : a + 4'd7;\n"
       "    of = '{7: t, 0: s, default: '0};\n"
       "  end\n"
       "  st_t se;\n"
       "  assign oe = se;\n"
       "  assign se = t ? '{x: 3'd5, n: '0, z: a} : '{a[2:0], 3'b101, ~a};\n"
       "endmodule\n"},
      {"ra",
       "module ra(input [3:0] a, output [7:0] o);\n"
       "  assign o[3:0] = '{default: 1'b0};\n"
       "  assign o[7:4] = a;\n"
       "endmodule\n"},
      {"rb",
       "module rb(input [3:0] a, output [3:0] o);\n"
       "  assign o = ~'{a[0], a[1], a[2], a[3]};\n"
       "endmodule\n"},
      {"rc",
       "module rc(input [3:0] a, output [3:0] o);\n"
       "  assign o = '{a[0], a[1]};\n"
       "endmodule\n"},
      {"rd",
       "module rd(input [3:0] a, output [3:0] o);\n"
       "  typedef struct packed { logic [1:0] x; logic [1:0] y; } t;\n"
       "  t s;\n"
       "  assign s = '{x: a[1:0], w: a[3:2]};\n"
       "  assign o = s;\n"
       "endmodule\n"},
      {"re",
       "module re(input [3:0] a, output [3:0] o);\n"
       "  typedef struct packed { logic [1:0] x; logic [1:0] y; } t;\n"
       "  t s;\n"
       "  assign s = '{x: a[1:0]};\n"
       "  assign o = s;\n"
       "endmodule\n"},
      {"rf",
       "module rf(input [3:0] a, output [3:0] o);\n"
       "  assign o = '{4: a[0], default: 1'b0};\n"
       "endmodule\n"},
      {"rg",
       "module rg(input [3:0] a, output [3:0] o);\n"
       "  localparam P = 2;\n"
       "  assign o = '{P: a[0], default: 1'b0};\n"
       "endmodule\n"},
      {"rh",
       "module rh(input [3:0] a, input s, output [3:0] o);\n"
       "  typedef struct packed { logic [1:0] u; logic v; } in_t;\n"
       "  typedef struct packed { logic x; in_t n; } t;\n"
       "  t q;\n"
       "  assign q = '{x: a[0], default: s};\n"
       "  assign o = q;\n"
       "endmodule\n"},
      {"ri",
       "module ri(input [3:0] a, output [3:0] o);\n"
       "  typedef union packed { logic [3:0] x; logic [3:0] y; } t;\n"
       "  t u;\n"
       "  assign u = '{x: a};\n"
       "  assign o = u;\n"
       "endmodule\n"},
      {"rj",
       "module rj(input [3:0] a, input s, t, output [3:0] o);\n"
       "  assign o = s ? (t ? '{default: 1'b1} : a) : a;\n"
       "endmodule\n"},
      {"rk",
       "module rk(input [3:0] a, output [3:0] o);\n"
       "  assign o = '{1: a[0], 1: a[1], default: 1'b0};\n"
       "endmodule\n"},
      {"rl",
       "module rl(input [3:0] a, output [3:0] o);\n"
       "  typedef struct packed { logic [1:0] x; logic [1:0] y; } t;\n"
       "  t s;\n"
       "  assign s = '{x: a[1:0], logic: 1'b0};\n"
       "  assign o = s;\n"
       "endmodule\n"},
  };
  std::string files;
  for (const auto& x : src) {
    std::ofstream f(d / (std::string(x[0]) + ".sv"));
    f << x[1];
    files += std::string(" ") + x[0] + ".sv";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o out" + files, log);
  log = generic(log);
  const std::string ap = readFile(d / "out" / "ap.vhd");
  for (const char* x : {
           "  sa <= std_logic_vector((sv_u(a(2 downto 0)) & (sv_u(a(1 downto "
           "0)) & sv_u(s)) & resize(sv_u(t), 4)));\n",
           "  p <= std_logic_vector(sv_rep(resize(sv_u(s), 4), 2));\n",
           "  p3 <= std_logic_vector(((resize(sv_u(a(1 downto 0)), 4) & "
           "unsigned'(\"1001\")) & sv_rep(resize(resize(sv_u(a), maximum(4, "
           "a'length)), 4), 2) & (resize(sv_u(a(1 downto 0)), 4) & "
           "unsigned'(\"1001\"))));\n",
           "  ob <= std_logic_vector(sv_rep(resize(sv_u(a(1 downto 0)), 1), "
           "4));\n",
           "  pa <= std_logic_vector((sv_u(a(1 downto 0)) & "
           "resize(resize((sv_u(s) & sv_u(t)), maximum(2, (1 + 1))), 2) & "
           "unsigned'(\"01\") & resize(resize((sv_u(s) & sv_u(t)), "
           "maximum(2, (1 + 1))), 2)));\n",
           "  se <= std_logic_vector(sv_sel(sv_truth(sv_u(t)), "
           "(unsigned'(\"101\") & to_unsigned(0, 3) & resize(resize(sv_u(a), "
           "maximum(4, a'length)), 4)), (sv_u(a(2 downto 0)) & "
           "unsigned'(\"101\") & resize((not resize(sv_u(a), maximum(4, "
           "a'length))), 4))));\n",
           "    v_oc := std_logic_vector(resize(sv_sel(sv_truth(sv_u(s)), "
           "resize(sv_rep(unsigned'(\"1\"), 8), maximum(8, "
           "maximum(a'length, 4))), ",
           "    \\v_of\\ := std_logic_vector((sv_u(t) & "
           "sv_rep(to_unsigned(0, 1), 6) & sv_u(s)));\n",
       })
    EXPECT_NE(ap.find(x), std::string::npos) << x << "\n" << ap << log;
  for (const char* x : {
           "ra.sv:2:19: Cannot translate into the target language: "
           "assignment pattern to a target of a type not known",
           "rb.sv:2:15: Cannot translate into the target language: "
           "assignment pattern whose type its context does not give",
           "rc.sv:2:14: Cannot translate into the target language: "
           "assignment pattern of a number of elements other than its type's",
           "rd.sv:4:14: Cannot translate into the target language: "
           "assignment pattern of a member the type does not have: w",
           "re.sv:4:14: Cannot translate into the target language: "
           "assignment pattern that gives no value to a member: y",
           "rf.sv:2:14: Cannot translate into the target language: "
           "assignment pattern of an index the type does not have: 4",
           "rg.sv:3:19: Cannot translate into the target language: "
           "assignment pattern of a packed array keyed by a name: P",
           "rh.sv:5:34: Cannot translate into the target language: "
           "default of an assignment pattern for a member of a structure or a "
           "packed array type, of a value other than 0, '0 or '1",
           "ri.sv:4:14: Cannot translate into the target language: "
           "assignment pattern of a union",
           "rj.sv:2:14: Cannot translate into the target language: "
           "assignment pattern in a conditional of a conditional",
           "rk.sv:2:28: Cannot translate into the target language: "
           "assignment pattern of a key given twice: 1",
           "rl.sv:4:34: Cannot translate into the target language: "
           "assignment pattern of a key that is not a member name",
       })
    EXPECT_NE(log.find(x), std::string::npos) << x << "\n" << log;
  for (const char* f :
       {"ra.vhd", "rb.vhd", "rc.vhd", "rd.vhd", "re.vhd", "rf.vhd", "rg.vhd",
        "rh.vhd", "ri.vhd", "rj.vhd", "rk.vhd", "rl.vhd"})
    EXPECT_FALSE(fs::exists(d / "out" / f)) << f;
}

// A configuration that binds an instance to another module (IEEE
// 1800-2023 33.4): the definition's reference names the module of the
// source, so the translation would bind it.  Refused; a configuration of
// the same binding is translated.
TEST(Translator, ConfigurationBinding) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "dut.sv");
    f << "module op_add(input logic [7:0] a, b, output logic [7:0] y);\n"
         "  assign y = a + b;\n"
         "endmodule\n"
         "module dut(input logic [7:0] a, b, output logic [7:0] y, r);\n"
         "  op_add u_op (.a(a), .b(b), .y(y));\n"
         "  op_add u_ref(.a(a), .b(b), .y(r));\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "xor.sv");
    f << "module op_xor(input logic [7:0] a, b, output logic [7:0] y);\n"
         "  assign y = a ^ b;\n"
         "endmodule\n"
         "config cfg;\n"
         "  design work.dut;\n"
         "  default liblist work;\n"
         "  instance dut.u_op use work.op_xor;\n"
         "endconfig\n";
  }
  {
    std::ofstream f(d / "same.sv");
    f << "config same;\n"
         "  design work.dut;\n"
         "  default liblist work;\n"
         "  instance dut.u_op use work.op_add;\n"
         "endconfig\n";
  }
  std::string log;
  run(d, "-parse -cfg cfg -sv2vhd -o out dut.sv xor.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("dut.sv:5:10: Cannot translate into the target "
                     "language: instance bound by a configuration to "
                     "work@op_xor in place of work@op_add (the binding is "
                     "not translated)"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out" / "dut.vhd"));
  std::string same;
  run(d, "-parse -cfg same -sv2vhd -o out2 dut.sv same.sv", same);
  EXPECT_EQ(same.find("UH0771"), std::string::npos) << same;
  EXPECT_NE(readFile(d / "out2" / "dut.vhd").find("u_op : entity work.op_add"),
            std::string::npos)
      << same;
}

// A local parameter of the child is a constant of its architecture, of
// any type: never in the generic map of an instance (an integer one of a
// value of its parameters was).
TEST(Translator, LocalparamNotGeneric) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "dut.sv");
    f << "module sub #(parameter int x = 4) (output logic [3:0] o);\n"
         "  localparam int y = x;\n"
         "  assign o = 4'(y);\n"
         "endmodule\n"
         "module dut(output logic [3:0] o, p);\n"
         "  sub u (.o(o));\n"
         "  sub #(.x(5)) v (.o(p));\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -top dut -o out dut.sv", log);
  EXPECT_EQ(log.find("UH0771"), std::string::npos) << log;
  const std::string vhd = readFile(d / "out" / "dut.vhd");
  EXPECT_NE(vhd.find("  constant y : integer := x;"), std::string::npos) << vhd;
  EXPECT_EQ(vhd.find("y =>"), std::string::npos) << vhd;
  EXPECT_NE(vhd.find("x => 5"), std::string::npos) << vhd;
}

// VHDL analyses an entity before its instances: translated.f lists the
// file of a child before the file that instantiates it, whatever the order
// of the command line; two files that instantiate each other's modules
// have no order.
TEST(Translator, FileOrderOfInstances) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "top.sv");
    f << "module top(input logic a, output logic y);\n"
         "  mid u (.a(a), .y(y));\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "mid.sv");
    f << "module mid(input logic a, output logic y);\n"
         "  leaf u (.a(a), .y(y));\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "leaf.sv");
    f << "module leaf(input logic a, output logic y);\n"
         "  assign y = ~a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -top top -o out top.sv mid.sv leaf.sv", log);
  EXPECT_EQ(log.find("UH0771"), std::string::npos) << log;
  EXPECT_EQ(readFile(d / "out" / "translated.f"),
            "sv2vhd_pkg.vhd\nleaf.vhd\nmid.vhd\ntop.vhd\n")
      << log;
  {
    std::ofstream f(d / "a.sv");
    f << "module ma(input logic a, output logic y);\n"
         "  mb u (.a(a), .y(y));\n"
         "endmodule\n"
         "module mc(input logic a, output logic y);\n"
         "  assign y = a;\n"
         "endmodule\n";
  }
  {
    std::ofstream f(d / "b.sv");
    f << "module mb(input logic a, output logic y);\n"
         "  mc u (.a(a), .y(y));\n"
         "endmodule\n";
  }
  run(d, "-parse -sv2vhd -top ma -o out2 a.sv b.sv", log);
  log = generic(log);
  EXPECT_NE(log.find("a.sv Cannot translate into the target language: "
                     "files that depend on each other (by an instance or a "
                     "call of a function declared outside a module): no "
                     "order of analysis"),
            std::string::npos)
      << log;
}

// The support package that -sv2vhd writes, read back by -vhd2sv: it
// translates to nothing, and each of its functions is the SystemVerilog
// expression of its value, X and Z bits included (each proven against
// the package under yosys + uhdm2rtlil, with and without X, and under
// nvc against Verilator).  A package of that name of another text is
// translated as any other.
TEST(Translator, SupportPackageReadBack) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "top.sv");
    f << "module top(input logic a, output logic y);\n"
         "  assign y = ~a;\n"
         "endmodule\n";
  }
  std::string log;
  run(d, "-parse -sv2vhd -o vhd top.sv", log);
  ASSERT_TRUE(fs::exists(d / "vhd" / "sv2vhd_pkg.vhd")) << log;
  {
    std::ofstream f(d / "vhd" / "fns.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity fns is\n";
    f << "  port (\n";
    f << "    a, b : in std_logic_vector(7 downto 0);\n";
    f << "    c    : in std_logic_vector(3 downto 0);\n";
    f << "    n    : in std_logic_vector(3 downto 0);\n";
    f << "    s    : in std_logic;\n";
    f << "    ia, ib : in integer range -100 to 100;\n";
    f << "    o_u, o_sel, o_2s, o_neg, o_div, o_mod, o_divs, o_mods : out "
         "std_logic_vector(7 downto 0);\n";
    f << "    o_shl, o_shr, o_sra : out std_logic_vector(7 downto 0);\n";
    f << "    o_int, o_intu : out std_logic_vector(11 downto 0);\n";
    f << "    o_rep : out std_logic_vector(11 downto 0);\n";
    f << "    o_us, o_ub, o_truth, o_lnot, o_land, o_lor : out std_logic;\n";
    f << "    o_eq, o_ne, o_lt, o_le, o_gt, o_ge : out std_logic;\n";
    f << "    o_lts, o_les, o_gts, o_ges, o_ceq, o_cne, o_ceq2 : out "
         "std_logic;\n";
    f << "    o_and, o_or, o_xor, o_bit, o_bitsel : out std_logic;\n";
    f << "    o_true, o_is1, o_in, o_known : out std_logic;\n";
    f << "    o_ieq, o_ine, o_ilt, o_ile, o_igt, o_ige, o_iceq, o_icne : out "
         "std_logic;\n";
    f << "    o_clog2 : out integer range 0 to 31;\n";
    f << "    o_eqm : out std_logic);\n";
    f << "end entity;\n";
    f << "architecture r of fns is\n";
    f << "  signal ua, ub : unsigned(7 downto 0);\n";
    f << "  signal un : unsigned(3 downto 0);\n";
    f << "begin\n";
    f << "  ua <= sv_u(a);\n";
    f << "  ub <= sv_u(b);\n";
    f << "  un <= sv_u(n);\n";
    f << "  o_u <= std_logic_vector(sv_u(a));\n";
    f << "  o_sel <= std_logic_vector(sv_sel(sv_u(c), ua, ub));\n";
    f << "  o_2s <= std_logic_vector(sv_2s(ua));\n";
    f << "  o_neg <= std_logic_vector(sv_neg(ua));\n";
    f << "  o_div <= std_logic_vector(sv_div(ua, ub));\n";
    f << "  o_mod <= std_logic_vector(sv_mod(ua, ub));\n";
    f << "  o_divs <= std_logic_vector(sv_divs(ua, ub));\n";
    f << "  o_mods <= std_logic_vector(sv_mods(ua, ub));\n";
    f << "  o_shl <= std_logic_vector(sv_shl(ua, un));\n";
    f << "  o_shr <= std_logic_vector(sv_shr(ua, un));\n";
    f << "  o_sra <= std_logic_vector(sv_sra(ua, un));\n";
    f << "  o_int <= std_logic_vector(sv_int(ia, 12));\n";
    f << "  o_intu <= std_logic_vector(sv_intu(ia, 12));\n";
    f << "  o_rep <= std_logic_vector(sv_rep(sv_u(c), 3));\n";
    f << "  o_us <= sv_bit(sv_u(s));\n";
    f << "  o_ub <= sv_bit(sv_u(ia = ib));\n";
    f << "  o_truth <= sv_bit(sv_truth(ua));\n";
    f << "  o_lnot <= sv_bit(sv_lnot(ua));\n";
    f << "  o_land <= sv_bit(sv_land(ua, ub));\n";
    f << "  o_lor <= sv_bit(sv_lor(ua, ub));\n";
    f << "  o_eq <= sv_bit(sv_eq(ua, ub));\n";
    f << "  o_eqm <= sv_bit(sv_eq(ua, un));\n";
    f << "  o_ne <= sv_bit(sv_ne(ua, ub));\n";
    f << "  o_lt <= sv_bit(sv_lt(ua, un));\n";
    f << "  o_le <= sv_bit(sv_le(ua, ub));\n";
    f << "  o_gt <= sv_bit(sv_gt(ua, ub));\n";
    f << "  o_ge <= sv_bit(sv_ge(un, ub));\n";
    f << "  o_lts <= sv_bit(sv_lts(ua, un));\n";
    f << "  o_les <= sv_bit(sv_les(ua, ub));\n";
    f << "  o_gts <= sv_bit(sv_gts(ua, ub));\n";
    f << "  o_ges <= sv_bit(sv_ges(un, ub));\n";
    f << "  o_ceq <= sv_bit(sv_ceq(ua, ub));\n";
    f << "  o_cne <= sv_bit(sv_cne(ua, ub));\n";
    f << "  o_ceq2 <= sv_bit(sv_ceq(ua, un));\n";
    f << "  o_and <= sv_bit(sv_and(ua));\n";
    f << "  o_or <= sv_bit(sv_or(ua));\n";
    f << "  o_xor <= sv_bit(sv_xor(ua));\n";
    f << "  o_bit <= sv_bit(ua);\n";
    f << "  o_bitsel <= sv_bitsel(a, un);\n";
    f << "  o_true <= '1' when sv_true(ua) else '0';\n";
    f << "  o_is1 <= '1' when sv_is1(ua) else '0';\n";
    f << "  o_in <= '1' when sv_in(a, un) else '0';\n";
    f << "  o_known <= '1' when sv_known(ua) else '0';\n";
    f << "  o_ieq <= '1' when sv_eq(ia, ib) else '0';\n";
    f << "  o_ine <= '1' when sv_ne(ia, ib) else '0';\n";
    f << "  o_ilt <= '1' when sv_lt(ia, ib) else '0';\n";
    f << "  o_ile <= '1' when sv_le(ia, ib) else '0';\n";
    f << "  o_igt <= '1' when sv_gt(ia, ib) else '0';\n";
    f << "  o_ige <= '1' when sv_ge(ia, ib) else '0';\n";
    f << "  o_iceq <= '1' when sv_ceq(ia, ib) else '0';\n";
    f << "  o_icne <= '1' when sv_cne(ia, ib) else '0';\n";
    f << "  o_clog2 <= sv_clog2(ia);\n";
    f << "end architecture;\n";
  }
  run(d / "vhd", "-parse -vhd2sv -o ../sv sv2vhd_pkg.vhd fns.vhd", log);
  const std::string pkg = readFile(d / "sv" / "sv2vhd_pkg.sv");
  EXPECT_EQ(pkg.find("package"), std::string::npos) << pkg << log;
  const std::string sv = readFile(d / "sv" / "fns.sv");
  EXPECT_EQ(sv.find("sv2vhd_pkg"), std::string::npos) << sv << log;
  for (const char* a :
       {"assign o_u = $unsigned($unsigned(8'(a)));",
        "assign o_sel = $unsigned((1'($unsigned(4'($unsigned(4'(c))))) ? "
        "$unsigned(8'(ua)) : $unsigned(8'(ub))));",
        "assign o_2s = $unsigned($unsigned(8'(longint'($unsigned(8'(ua))))));",
        "assign o_neg = $unsigned(8'(-$unsigned(8'(ua))));",
        "assign o_div = $unsigned(8'($unsigned(8'(ua)) / $unsigned(8'(ub))));",
        "assign o_mod = $unsigned(8'($unsigned(8'(ua)) % $unsigned(8'(ub))));",
        "assign o_divs = $unsigned($unsigned(8'($signed($unsigned(8'(ua))) / "
        "$signed($unsigned(8'(ub))))));",
        "assign o_mods = $unsigned($unsigned(8'($signed($unsigned(8'(ua))) % "
        "$signed($unsigned(8'(ub))))));",
        "assign o_shl = $unsigned((((^$unsigned(4'(un))) === 1'bx) ? 8'(0) : "
        "8'($unsigned(8'(ua)) << $unsigned(4'(un)))));",
        "assign o_shr = $unsigned((((^$unsigned(4'(un))) === 1'bx) ? 8'(0) : "
        "8'($unsigned(8'(ua)) >> $unsigned(4'(un)))));",
        "assign o_sra = $unsigned((((^$unsigned(4'(un))) === 1'bx) ? "
        "$unsigned(8'($signed($unsigned(8'(ua))) >>> 7)) : "
        "$unsigned(8'($signed($unsigned(8'(ua))) >>> $unsigned(4'(un))))));",
        "assign o_int = $unsigned($unsigned(12'(int'(ia))));",
        "assign o_intu = $unsigned(12'($unsigned(int'(ia))));",
        "assign o_rep = $unsigned({3{$unsigned(4'($unsigned(4'(c))))}});",
        "assign o_us = 1'($unsigned(1'((s))));",
        "assign o_ub = 1'($unsigned(1'((((int'(ia) == int'(ib))) ? 1'b1 : "
        "1'b0))));",
        "assign o_truth = 1'($unsigned(1'((|$unsigned(8'(ua))))));",
        "assign o_lnot = 1'($unsigned(1'((!1'($unsigned(8'(ua)))))));",
        "assign o_land = 1'($unsigned(1'((1'($unsigned(8'(ua))) && "
        "1'($unsigned(8'(ub)))))));",
        "assign o_lor = 1'($unsigned(1'((1'($unsigned(8'(ua))) || "
        "1'($unsigned(8'(ub)))))));",
        "assign o_eq = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) == "
        "$unsigned(8'(ub))))));",
        "assign o_eqm = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(4'(un))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) == "
        "$unsigned(4'(un))))));",
        "assign o_ne = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) != "
        "$unsigned(8'(ub))))));",
        "assign o_lt = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(4'(un))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) < "
        "$unsigned(4'(un))))));",
        "assign o_le = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) <= "
        "$unsigned(8'(ub))))));",
        "assign o_gt = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $unsigned(8'(ua)) > "
        "$unsigned(8'(ub))))));",
        "assign o_ge = 1'($unsigned(1'((((^{$unsigned(4'(un)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $unsigned(4'(un)) >= "
        "$unsigned(8'(ub))))));",
        "assign o_lts = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(4'(un))}) === 1'bx) ? 1'bx : $signed($unsigned(8'(ua))) < "
        "$signed($unsigned(4'(un)))))));",
        "assign o_les = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $signed($unsigned(8'(ua))) <= "
        "$signed($unsigned(8'(ub)))))));",
        "assign o_gts = 1'($unsigned(1'((((^{$unsigned(8'(ua)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $signed($unsigned(8'(ua))) > "
        "$signed($unsigned(8'(ub)))))));",
        "assign o_ges = 1'($unsigned(1'((((^{$unsigned(4'(un)), "
        "$unsigned(8'(ub))}) === 1'bx) ? 1'bx : $signed($unsigned(4'(un))) >= "
        "$signed($unsigned(8'(ub)))))));",
        "assign o_ceq = 1'($unsigned(1'(($unsigned(8'(ua)) === "
        "$unsigned(8'(ub))))));",
        "assign o_cne = 1'($unsigned(1'(($unsigned(8'(ua)) !== "
        "$unsigned(8'(ub))))));",
        "assign o_ceq2 = 1'($unsigned(1'(1'b0)));",
        "assign o_and = 1'($unsigned(1'((&$unsigned(8'(ua))))));",
        "assign o_or = 1'($unsigned(1'((|$unsigned(8'(ua))))));",
        "assign o_xor = 1'($unsigned(1'((^$unsigned(8'(ua))))));",
        "assign o_bit = 1'($unsigned(8'(ua)));",
        "assign o_bitsel = a[$unsigned(4'(un))];",
        "assign o_true = (((|$unsigned(8'(ua))) === 1'b1) ? 1'b1 : 1'b0);",
        "assign o_is1 = ((1'($unsigned(8'(ua))) === 1'b1) ? 1'b1 : 1'b0);",
        "assign o_in = ((!((^$unsigned(4'(un))) === 1'bx) && $unsigned(4'(un)) "
        "<= 7 && $unsigned(4'(un)) >= 0) ? 1'b1 : 1'b0);",
        "assign o_known = ((!((^$unsigned(8'(ua))) === 1'bx)) ? 1'b1 : 1'b0);",
        "assign o_ieq = ((int'(ia) == int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_ine = ((int'(ia) != int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_ilt = ((int'(ia) < int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_ile = ((int'(ia) <= int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_igt = ((int'(ia) > int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_ige = ((int'(ia) >= int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_iceq = ((int'(ia) == int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_icne = ((int'(ia) != int'(ib)) ? 1'b1 : 1'b0);",
        "assign o_clog2 = 5'(((int'(ia)) <= 1 ? 0 : $clog2(int'(ia))));"})
    EXPECT_NE(sv.find(a), std::string::npos) << a << "\n" << sv << log;
  // A concatenation of unsigned values is an unsigned (resized), and the
  // width of sv_int a generic.
  {
    std::ofstream f(d / "vhd" / "gen.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity gen is\n";
    f << "  generic (W : natural := 6);\n";
    f << "  port (a : in std_logic_vector(3 downto 0); i : in integer range -8 "
         "to 7;\n";
    f << "        y : out std_logic_vector(9 downto 0);\n";
    f << "        z : out std_logic_vector(W - 1 downto 0));\n";
    f << "end entity;\n";
    f << "architecture r of gen is\n";
    f << "begin\n";
    f << "  y <= std_logic_vector(resize(sv_u(a) & sv_u(a), 10));\n";
    f << "  z <= std_logic_vector(sv_int(i, W));\n";
    f << "end architecture;\n";
  }
  std::string gen;
  run(d / "vhd", "-parse -vhd2sv -o ../svg sv2vhd_pkg.vhd gen.vhd", gen);
  const std::string gsv = readFile(d / "svg" / "gen.sv");
  EXPECT_NE(gsv.find("assign y = $unsigned($unsigned(10'({$unsigned(4'(a)), "
                     "$unsigned(4'(a))})));"),
            std::string::npos)
      << gsv << gen;
  EXPECT_NE(gsv.find("assign z = $unsigned($unsigned((W)'(int'(i))));"),
            std::string::npos)
      << gsv << gen;
  // Calls whose value is not that of a SystemVerilog expression here.
  {
    std::ofstream f(d / "vhd" / "bad.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity r_sel is\n";
    f << "  port (c : in unsigned(0 downto 0); a : in unsigned(7 downto 0);\n";
    f << "        b : in unsigned(3 downto 0); y : out unsigned(7 downto "
         "0));\n";
    f << "end entity;\n";
    f << "architecture r of r_sel is\n";
    f << "begin\n";
    f << "  y <= sv_sel(c, a, b);\n";
    f << "end architecture;\n";
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity r_2s is\n";
    f << "  port (a : in unsigned(71 downto 0); y : out unsigned(71 downto "
         "0));\n";
    f << "end entity;\n";
    f << "architecture r of r_2s is\n";
    f << "begin\n";
    f << "  y <= sv_2s(a);\n";
    f << "end architecture;\n";
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity r_bitsel is\n";
    f << "  port (a, b : in std_logic_vector(7 downto 0); i : in unsigned(2 "
         "downto 0);\n";
    f << "        y : out std_logic);\n";
    f << "end entity;\n";
    f << "architecture r of r_bitsel is\n";
    f << "begin\n";
    f << "  y <= sv_bitsel(a and b, i);\n";
    f << "end architecture;\n";
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "use work.sv2vhd_pkg.all;\n";
    f << "entity r_rep is\n";
    f << "  port (a : in unsigned(3 downto 0); y : out unsigned(3 downto "
         "0));\n";
    f << "end entity;\n";
    f << "architecture r of r_rep is\n";
    f << "begin\n";
    f << "  y <= a or resize(sv_rep(a, 0), 4);\n";
    f << "end architecture;\n";
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "entity r_max is\n";
    f << "  port (a, b : in std_logic; y : out std_logic);\n";
    f << "end entity;\n";
    f << "architecture r of r_max is\n";
    f << "begin\n";
    f << "  y <= maximum(a, b);\n";
    f << "end architecture;\n";
  }
  std::string bad;
  run(d / "vhd", "-parse -vhd2sv -o ../svb sv2vhd_pkg.vhd bad.vhd", bad);
  bad = generic(bad);
  for (const char* r :
       {"bad.vhd:11:8: Cannot translate into the target language: call of "
        "sv_sel of values not of one width",
        "bad.vhd:22:8: Cannot translate into the target language: call of "
        "sv_2s of a vector of more than 64 bits",
        "bad.vhd:34:8: Cannot translate into the target language: call of "
        "sv_bitsel of a value that is not a vector of the design",
        "bad.vhd:45:20: Cannot translate into the target language: call of "
        "sv_rep of a count that is not a constant of at least 1",
        "bad.vhd:54:8: Cannot translate into the target language: call of "
        "maximum of values that are not two integers"})
    EXPECT_NE(bad.find(r), std::string::npos) << r << "\n" << bad;
  // Another text: its functions are not those of -sv2vhd.
  {
    std::ofstream f(d / "vhd" / "sv2vhd_pkg.vhd", std::ios::app);
    f << "-- changed\n";
  }
  std::string changed;
  run(d / "vhd", "-parse -vhd2sv -o ../sv2 sv2vhd_pkg.vhd fns.vhd", changed);
  // (Its subprograms are then those of any package: a call of a slice of
  // an unconstrained formal is refused.)
  EXPECT_NE(changed.find("actual of an unconstrained formal"),
            std::string::npos)
      << changed;
}

// maximum / minimum of two integers (numeric_std's, which -sv2vhd's
// widths call, or the predefined one): an int, signed, as VHDL's
// integer; of two constants, the constant.
TEST(Translator, MaximumMinimum) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "mx.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "entity mx is\n";
    f << "  port (ia, ib : in integer range -100 to 100;\n";
    f << "        a : in std_logic_vector(3 downto 0);\n";
    f << "        y0, y1, y2 : out integer range -100 to 100;\n";
    f << "        v : out std_logic_vector(7 downto 0));\n";
    f << "end entity;\n";
    f << "architecture r of mx is\n";
    f << "begin\n";
    f << "  y0 <= maximum(ia, ib);\n";
    f << "  y1 <= minimum(ia, ib);\n";
    f << "  y2 <= maximum(-3, -5);\n";
    f << "  v <= std_logic_vector(resize(unsigned(a), maximum(v'length, "
         "a'length)));\n";
    f << "end architecture;\n";
  }
  std::string log;
  run(d, "-parse -vhd2sv -o out mx.vhd", log);
  const std::string sv = readFile(d / "out" / "mx.sv");
  for (const char* a :
       {"assign y0 = 8'(((int'(ia)) > (int'(ib)) ? (int'(ia)) : (int'(ib))));",
        "assign y1 = 8'(((int'(ia)) < (int'(ib)) ? (int'(ia)) : (int'(ib))));",
        "assign y2 = 8'(-3);",
        "assign v = $unsigned($unsigned(8'($unsigned(a))));"})
    EXPECT_NE(sv.find(a), std::string::npos) << a << "\n" << sv << log;
  // numeric_std's overload of two unsigned values is not the integer one.
  {
    std::ofstream f(d / "mu.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.numeric_std.all;\n";
    f << "entity mu is\n";
    f << "  port (a, b : in std_logic_vector(3 downto 0);\n";
    f << "        y : out std_logic_vector(3 downto 0));\n";
    f << "end entity;\n";
    f << "architecture r of mu is\n";
    f << "begin\n";
    f << "  y <= std_logic_vector(minimum(unsigned(a), unsigned(b)));\n";
    f << "end architecture;\n";
  }
  log.clear();
  run(d, "-parse -vhd2sv -o out2 mu.vhd", log);
  EXPECT_NE(log.find("mu.vhd:10:"), std::string::npos) << log;
  EXPECT_NE(log.find("call of minimum of values that are not two integers"),
            std::string::npos)
      << log;
  EXPECT_FALSE(fs::exists(d / "out2" / "mu.sv")) << log;
}

// std_logic_arith compares a vector with an integer after CONV_SIGNED(R,
// L'length + 1) (UNSIGNED), CONV_SIGNED(R, L'length) (SIGNED): the
// integer's low bits, as a signed number.
TEST(Translator, ArithIntegerCompare) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "sa.vhd", std::ios::binary);
    f << "library ieee;\n";
    f << "use ieee.std_logic_1164.all;\n";
    f << "use ieee.std_logic_arith.all;\n";
    f << "entity sa is\n";
    f << "  port (ri : in integer; l4 : in std_logic_vector(3 downto 0);\n";
    f << "        ge, le, ek : out boolean);\n";
    f << "end entity;\n";
    f << "architecture rtl of sa is\n";
    f << "begin\n";
    f << "  ge <= unsigned(l4) >= ri;\n";
    f << "  le <= ri <= signed(l4);\n";
    f << "  ek <= unsigned(l4) = 16;\n";
    f << "end architecture;\n";
  }
  std::string log;
  run(d, "-parse -vhd2sv -o out sa.vhd", log);
  const std::string sv = readFile(d / "out" / "sa.sv");
  for (const char* a :
       {"assign ge = ($signed({1'b0, $unsigned(l4)}) >= $signed(5'(ri)));",
        "assign le = ($signed(4'(ri)) <= $signed(l4));",
        "assign ek = ($signed({1'b0, $unsigned(l4)}) == $signed(5'(16)));"})
    EXPECT_NE(sv.find(a), std::string::npos) << a << "\n" << sv << log;
}

// Without the options nothing is translated: the run writes no translated.f.
TEST(Translator, OffByDefault) {
  const fs::path d = scratch();
  std::string log;
  run(d, "-parse -o \"" + (d / "out").string() + "\"" + src("ip/leaf.vhd"),
      log);
  EXPECT_FALSE(fs::exists(d / "out" / "translated.f")) << log;
  EXPECT_EQ(log.find("UH077"), std::string::npos) << log;
}

// A use clause naming a library that is not declared, in a design whose
// source lines are shorter than the column of a location of another file:
// refusals, not a crash.
TEST(Translator, UndeclaredLibraryNoCrash) {
  const fs::path d = scratch();
  {
    std::ofstream f(d / "bv_arithmetic.vhd", std::ios::binary);
    f << "package bv_arithmetic is\n"
         "  procedure bv_sub ( bv1, bv2 : in bit_vector;\n"
         "\t\t      div_by_zero : out boolean );\n"
         "end package bv_arithmetic;";
  }
  {
    std::ofstream f(d / "ch_10_bvat.vhd", std::ios::binary);
    f << "entity bv_test is\nend entity bv_test;";
  }
  std::string sv;
  std::string log =
      vhd2sv(d, "bench.vhd",
             "use std.textio.all, bv_utilities.bv_arithmetic.all;\n"
             "architecture bench of bv_test is\nbegin\n  process is\n  begin\n"
             "  end process;\nend architecture bench;",
             sv,
             "\"" + (d / "bv_arithmetic.vhd").string() + "\" \"" +
                 (d / "ch_10_bvat.vhd").string() + "\"");
  EXPECT_NE(log.find("bench.vhd:4:3: Cannot translate into the target "
                     "language: process without a sensitivity list"),
            std::string::npos)
      << log;
}

// VHDL extended identifiers are case-sensitive: \foo\ and \Foo\ are two
// entities.
TEST(Translator, ExtendedIdentifierCase) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "xi.vhd",
      "entity \\foo\\ is\n  port (x : out integer);\nend entity;\n"
      "architecture a of \\foo\\ is\nbegin\n  x <= 1;\nend architecture;\n"
      "entity \\Foo\\ is\n  port (x : out integer);\nend entity;\n"
      "architecture a of \\Foo\\ is\nbegin\n  x <= 2;\nend architecture;\n"
      "entity xi is\n  port (a, b : out integer);\nend entity;\n"
      "architecture a of xi is\nbegin\n"
      "  u1: entity work.\\foo\\ port map (a);\n"
      "  u2: entity work.\\Foo\\ port map (b);\nend architecture;\n",
      sv);
  EXPECT_NE(sv.find("\\\\foo\\  u1 (.x(a));"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("\\\\Foo\\  u2 (.x(b));"), std::string::npos) << sv << log;
}

// Under default binding, the generics of a component instance take the
// defaults of the component declaration, not those of the entity.
TEST(Translator, ComponentGenericDefaults) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "cg.vhd",
      "entity sub is\n"
      "  generic (x : integer := 5; y : boolean := true; z : integer := 1);\n"
      "  port (o : out integer; b : out boolean);\nend entity;\n"
      "architecture a of sub is\nbegin\n  o <= x + z;\n  b <= y;\n"
      "end architecture;\n"
      "entity cg is\n  port (o1, o2 : out integer; b1 : out boolean);\n"
      "end entity;\narchitecture a of cg is\n  component sub is\n"
      "    generic (y : boolean := false; x : integer := 7; "
      "z : integer := 1);\n"
      "    port (o : out integer; b : out boolean);\n  end component;\n"
      "begin\n  u1 : component sub port map (o => o1, b => b1);\n"
      "  u2 : sub generic map (z => 3) port map (o => o2, b => open);\n"
      "end architecture;\n",
      sv);
  EXPECT_NE(sv.find("sub #(.x(7), .y(0), .z(1)) u1 (.o(o1), .b(b1));"),
            std::string::npos)
      << sv << log;
  EXPECT_NE(sv.find("sub #(.z(3), .x(7), .y(0)) u2 (.o(o2), .b());"),
            std::string::npos)
      << sv << log;
}

// `use work.p1;` makes the name p1 visible, none of its items: the items
// are named p1::t, and two packages of the same item names stay apart.
TEST(Translator, UsePackageName) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "up.vhd",
             "package p1 is\n  type ev is (e1, e2);\nend package;\n"
             "package p2 is\n  type ev is (e1, e2);\nend package;\n"
             "use work.p1;\nuse work.p2;\nentity up is\n"
             "  port (a : out p1.ev; b : out p2.ev);\nend entity;\n"
             "architecture rtl of up is\nbegin\n  a <= p1.e2;\n  b <= p2.e1;\n"
             "end architecture;\n",
             sv);
  EXPECT_EQ(sv.find("import"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("output p1::ev a"), std::string::npos) << sv << log;
  EXPECT_NE(sv.find("assign b = p2::e1;"), std::string::npos) << sv << log;
}

// The packages of the nvc library give values of the simulator.
TEST(Translator, NvcLibraryRefused) {
  const fs::path d = scratch();
  fs::create_directories(d / "nvc");
  {
    std::ofstream f(d / "nvc" / "sim_pkg.vhd", std::ios::binary);
    f << "package sim_pkg is\n  constant ieee_warnings : boolean := true;\n"
         "end package;\n";
  }
  {
    std::ofstream f(d / "libs.map", std::ios::binary);
    f << "library nvc nvc/sim_pkg.vhd;\n";
  }
  std::string sv;
  std::string log = vhd2sv(d, "nv.vhd",
                           "library nvc;\nuse nvc.sim_pkg.all;\n"
                           "entity nv is\n  port (e : out boolean);\n"
                           "end entity;\narchitecture a of nv is\nbegin\n"
                           "  e <= ieee_warnings;\nend architecture;\n",
                           sv, "-map libs.map");
  EXPECT_NE(log.find("Cannot translate into the target language: use of "
                     "package nvc.sim_pkg of the nvc simulator"),
            std::string::npos)
      << log;
  EXPECT_EQ(sv, "") << log;
}

// A process of wait statements (a testbench's): an always that runs it
// again, or an initial when it ends with a wait for ever.  Its signal
// assignments are nonblocking, so that a signal read after its assignment
// keeps the old value until the next wait; its variables are blocking and
// keep their values (module variables).
TEST(Translator, TimedProcesses) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "tp.vhd",
      "library ieee;\nuse ieee.std_logic_1164.all;\nentity tp is\nend;\n"
      "architecture t of tp is\n  signal c : std_logic := '0';\n"
      "  signal b : bit := '0';\n  signal n, s : integer := 0;\nbegin\n"
      "  process\n  begin\n    c <= '1';\n    b <= '1';\n"
      "    wait for 5 ns;\n    c <= '0';\n    b <= '0';\n"
      "    wait for 5 ns;\n  end process;\n"
      "  process (c)\n  begin\n    if rising_edge(c) then\n"
      "      n <= n + 1;\n    end if;\n  end process;\n"
      "  process\n    variable v : integer := 10;\n  begin\n"
      "    s <= 7;\n    v := v + 1;\n"
      "    report \"s = \" & integer'image(s) & \" v = \" & "
      "integer'image(v);\n"
      "    wait for 1 ns;\n    wait until rising_edge(c);\n"
      "    wait until rising_edge(b);\n    wait on n;\n"
      "    wait until n = 5;\n"
      "    assert n = 4 report \"n is not 4\" severity warning;\n"
      "    assert n = 5;\n    while v < 14 loop\n      v := v + 1;\n"
      "    end loop;\n    loop\n      exit when v = 16;\n      v := v + 1;\n"
      "    end loop;\n    std.env.finish;\n    wait;\n  end process;\n"
      "end;\n",
      sv);
  for (const char* want :
       {"  timeunit 1fs;\n  timeprecision 1fs;\n",
        "  always begin\n    c <= 1'b1;\n    b <= 1'b1;\n    #(5ns);\n",
        "  int v = 10;\n", "    s <= 7;\n    v = (v + 1);\n",
        "    $display(\"s = %0d v = %0d\", s, v);\n", "    #(1ns);\n",
        "      do begin\n        last = c;\n        @(c);\n",
        "      end while (!(last === 1'b0 && c === 1'b1));\n",
        "    @(posedge b);\n", "    @(n);\n",
        "    do @(n); while (!((n == 5)));\n",
        "    if (!((n == 4)))\n      $warning(\"n is not 4\");\n",
        "    if (!((n == 5)))\n      $error(\"Assertion violation.\");\n",
        "    while ((v < 14))\n",
        "    forever\n      begin\n        if ((v == 16)) break;\n",
        "    $finish;\n    wait (1'b0);\n  end\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// A process of a sensitivity list that reports runs as VHDL defines it:
// once at time 0, then at each event of its list (an always_comb would
// run again for the initial values).
TEST(Translator, ReportingProcess) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "rp.vhd",
             "entity rp is\n  port (a : in integer := 1);\nend;\n"
             "architecture t of rp is\nbegin\n  process (a)\n  begin\n"
             "    report \"a = \" & integer'image(a);\n"
             "    assert a > 0 report \"a is negative\" severity failure;\n"
             "  end process;\nend;\n",
             sv);
  EXPECT_NE(sv.find("  always begin\n    $display(\"a = %0d\", a);\n"
                    "    if (!((a > 0)))\n"
                    "      $fatal(1, \"a is negative\");\n    @(a);\n  end\n"),
            std::string::npos)
      << sv << log;
}

// A signal of a package: a variable of the package.
TEST(Translator, PackageSignal) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(d, "ps.vhd",
                           "package ps is\n  signal g : bit := '1';\n"
                           "end package;\n",
                           sv);
  EXPECT_NE(sv.find("package ps;\n  logic g = 1'b1;\nendpackage\n"),
            std::string::npos)
      << sv << log;
}

// tests/TranslateVhd2SvTb: a testbench (Surelog #5056) -- a clock and a
// reset of wait statements, a counter under test, a checker of reports,
// assertions and a finish.  Its expected/ files were written by the
// translator and checked by simulation: nvc 1.23.1 on tb.vhd and Verilator
// 5.054 --timing on expected/tb.sv print the same messages at the same
// times and finish at 61 ns.
TEST(Translator, Vhd2SvTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvTb";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// VHDL runs every process once at time 0 with the initial values of the
// signals; a concurrent assignment's value is an event a delta later
// (GHDL bug16287: a process that reports reads a signal a constant drives,
// and an alias of part of another one a concurrent waveform drives).  In a
// design whose processes see that, a concurrent assignment is its process
// of a signal assignment, and its signal keeps its initial value.
TEST(Translator, ConcurrentAssignmentAfterTimeZero) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "ci.vhd",
      "library ieee;\nuse ieee.std_logic_1164.all;\n"
      "use ieee.numeric_std.all;\nentity ci is\n"
      "  port (o : out integer);\nend;\narchitecture a of ci is\n"
      "  signal s64 : std_logic_vector(63 downto 0) := (others => '0');\n"
      "  alias a32 : std_logic_vector(31 downto 0) is s64(31 downto 0);\n"
      "  signal n : integer := 3;\nbegin\n"
      "  s64 <= X\"fedcba9876543210\";\n  o <= n + 1;\n"
      "  process (a32, o)\n  begin\n"
      "    report \"A32 = \" & integer'image(to_integer(unsigned(a32)));\n"
      "    report \"o = \" & integer'image(o);\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"  output int o = -2147483648\n", "  logic [63:0] s64 = '0;\n",
        "  initial s64 <= "
        "64'b1111111011011100101110101001100001110110010101000011001000010000;"
        "\n",
        "  always begin\n    o <= (n + 1);\n    @(n);\n  end\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
  EXPECT_EQ(sv.find("assign "), std::string::npos) << sv;
}

// A type a process declares is a module item before the process, once: the
// module's own declarations hold it (VESTS ch_05_22: a subtype of a
// process of a design of waits, declared twice, which tools refuse).
TEST(Translator, ProcessTypeDeclaredOnce) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "pt.vhd",
             "entity pt is\n  port (a, b : in bit; z : out bit);\nend;\n"
             "architecture t of pt is\nbegin\n  process (a, b) is\n"
             "    subtype bits_2 is bit_vector(1 downto 0);\n  begin\n"
             "    case bits_2'(a, b) is\n      when \"00\" => z <= '0';\n"
             "      when others => z <= '1';\n    end case;\n"
             "    report \"run\";\n  end process;\nend;\n",
             sv);
  const std::string t = "  typedef logic [1:0] bits_2;\n";
  const size_t first = sv.find(t);
  ASSERT_NE(first, std::string::npos) << sv << log;
  EXPECT_EQ(sv.find(t, first + 1), std::string::npos) << sv;
}

// A delay of a testbench (Surelog #5056).  A clock generator, a concurrent
// assignment of its own target's value: its driver has one pending
// transaction at most, so no delay mechanism deletes one; it runs at time
// 0 and at each event of the signal, as the process LRM 11.6 defines.  A
// waveform of a process that runs once, the only assignment of its signal
// there: every element matures, `s <= #(t) v`; a concurrent waveform that
// reads no signal is such a process, and so is one that ends with `wait;`
// after other waits.
TEST(Translator, Delays) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "dy.vhd",
      "library ieee;\nuse ieee.std_logic_1164.all;\nentity dy is\n"
      "  port (a : out bit);\nend;\n"
      "architecture t of dy is\n  signal clk : std_logic := '0';\n"
      "  signal n : integer := 0;\n  signal rst, go, st : std_logic;\n"
      "begin\n"
      "  clk <= not clk after 5 ns;\n  n <= n + 1 after 7 ns;\n"
      "  a <= '0', '1' after 1 ns;\n"
      "  process\n  begin\n    wait for 3 ns;\n    st <= '1' after 4 ns;\n"
      "    wait;\n  end process;\n"
      "  process\n  begin\n    rst <= '1', '0' after 22 ns;\n"
      "    go <= transport '0', '1' after 30 ns, '0' after 41 ns;\n"
      "    wait;\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"  timeunit 1fs;\n  timeprecision 1fs;\n", "  logic clk = 1'b0;\n",
        "  always begin\n    clk <= #(5ns) (~clk);\n    @(clk);\n  end\n",
        "  always begin\n    n <= #(7ns) (n + 1);\n    @(n);\n  end\n",
        "  initial begin\n    a <= 1'b0;\n    a <= #(1ns) 1'b1;\n  end\n",
        "    rst <= 1'b1;\n    rst <= #(22ns) 1'b0;\n",
        "    go <= 1'b0;\n    go <= #(30ns) 1'b1;\n    go <= #(41ns) 1'b0;\n",
        "  logic vhd2sv_tick = 1'b0;\n",
        "    #(3ns);\n    vhd2sv_tick <= !vhd2sv_tick;\n    @(vhd2sv_tick);\n",
        "    @(vhd2sv_tick);\n    st <= #(4ns) 1'b1;\n    wait (1'b0);\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// TIME and REAL (Surelog #5056): a time is a longint of femtoseconds, the
// unit of the translation; now is $time; a delay may be a static time; a
// report writes each value as VHDL's image of it.
TEST(Translator, TimeAndReal) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "tr.vhd",
             "entity tr is\nend;\narchitecture t of tr is\n"
             "  constant P : time := 10 ns;\n  type st is (Idle, Run);\n"
             "  signal s : st := Run;\n  signal b : boolean := true;\n"
             "begin\n  process\n    variable t : time;\n"
             "    variable r : real := 1.5;\n    variable i : integer;\n"
             "  begin\n    wait for P / 2;\n    t := now - 1.5 ns;\n"
             "    i := integer(r * 2.0) + t / 1 ps;\n    r := real(i) * 0.5;\n"
             "    report \"t=\" & time'image(t) & \" r=\" & real'image(r) & "
             "\" s=\" & st'image(s) & \" b=\" & boolean'image(b);\n"
             "    t := (t mod P) + (t rem 3 ns);\n"
             "    wait for P * 0.25;\n    wait;\n  end process;\nend;\n",
             sv);
  for (
      const char* want :
      {"  timeunit 1fs;\n", "  localparam longint P = 64'sd10000000;\n",
       "  longint t = longint'(64'h8000000000000000);\n", "  real r = 1.5;\n",
       "    #((P / 2));\n", "    t = (longint'($time) - 64'sd1500000);\n",
       "    i = (int'((r * 2.0)) + (t / 64'sd1000));\n",
       "    r = (real'(i) * 0.5);\n",
       "    t = ((((t % P) + P) % P) + (t % 64'sd3000000));\n",
       R"($display("t=%0d fs r=%.15g s=%s b=%s", t, r, ((s == Idle) ? string'("idle") : string'("run")), (b ? string'("true") : string'("false")));)",
       "    #(longint'(real'(P) * 0.25));\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// tests/TranslateVhd2SvTime: a testbench of time and real values (Surelog
// #5056).  Its expected/ files were written by the translator and checked
// by simulation: nvc 1.23.1 on tb.vhd and Verilator 5.054 --timing on
// expected/tb.sv print the same messages at the same times.
TEST(Translator, Vhd2SvTimeTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvTime";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// tests/TranslateVhd2SvDelays: a testbench of delays (Surelog #5056) -- a
// clock generator and a reset waveform of concurrent assignments, a
// stimulus waveform of a process that runs once, a counter under test.
// Its expected/ files were written by the translator and checked by
// simulation: nvc 1.23.1 on tb.vhd and Verilator 5.054 --timing on
// expected/tb.sv print the same messages at the same times and finish at
// 105 ns.
TEST(Translator, Vhd2SvDelaysTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvDelays";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// A transaction that matures at the time a process resumes is seen by it
// (VHDL updates the signals first); a delayed SystemVerilog assignment
// updates in the NBA region, after the active one: the process waits for
// it (vhd2sv_tick).
TEST(Translator, DelayedValueAtItsTime) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "dv.vhd",
             "entity dv is\nend;\narchitecture t of dv is\n"
             "  signal x : integer := 0;\nbegin\n  process\n  begin\n"
             "    x <= 15 after 10 ns;\n    wait for 10 ns;\n"
             "    assert x = 15 report \"x is not 15\";\n    wait;\n"
             "  end process;\nend;\n",
             sv);
  EXPECT_NE(sv.find("  logic vhd2sv_tick = 1'b0;\n"), std::string::npos)
      << sv << log;
  EXPECT_NE(sv.find("    x <= #(10ns) 15;\n    #(10ns);\n"
                    "    vhd2sv_tick <= !vhd2sv_tick;\n"
                    "    @(vhd2sv_tick);\n    if (!((x == 15)))\n"),
            std::string::npos)
      << sv << log;
}

// Subprograms (Surelog #5056): an automatic function of each, of a unique
// name among overloads (add__1, add__2); a recursive call; a procedure
// that neither waits nor drives a signal a void function, its out
// formals outputs (copied out at the return, as VHDL copies a scalar).
TEST(Translator, Subprograms) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "sp.vhd",
      "entity sp is\nend;\narchitecture t of sp is\n"
      "  function add(a, b : integer) return integer is\n  begin\n"
      "    return a + b;\n  end;\n"
      "  function add(a : bit_vector(3 downto 0); b : integer) return "
      "integer is\n  begin\n    return b + 1;\n  end;\n"
      "  function fact(n : integer) return integer is\n  begin\n"
      "    if n <= 1 then\n      return 1;\n    end if;\n"
      "    return n * fact(n - 1);\n  end;\n"
      "  procedure split(v : integer; q, r : out integer) is\n  begin\n"
      "    q := v / 10;\n    r := v rem 10;\n  end;\n"
      "  signal s : bit_vector(3 downto 0) := \"0011\";\nbegin\n  process\n"
      "    variable q, r : integer;\n  begin\n"
      "    split(fact(3) + 41, q, r);\n"
      "    report integer'image(add(q, r)) & integer'image(add(s, q));\n"
      "    wait;\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"  function automatic int add__1(input int a, input int b);\n"
        "    return (a + b);\n  endfunction\n",
        "  function automatic int add__2(input logic [3:0] a, input int b);\n",
        "    return (n * fact((n - 1)));\n",
        "  function automatic void split(input int v, output int q, output "
        "int r);\n    q = (v / 10);\n    r = (v % 10);\n  endfunction\n",
        "    split((fact(3) + 41), q, r);\n",
        R"($display("%0d%0d", add__1(q, r), add__2(s, q));)"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// A procedure of a signal formal it drives or waits on is inlined at each
// call, in a block of automatic variables, the formal its actual (a task
// takes no signal: a ref argument takes no nonblocking assignment); a
// function of an unconstrained formal is translated for the type of each
// actual, the attributes of the formal those of that type.
TEST(Translator, SubprogramsOfSignalsAndUnconstrainedFormals) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "ss.vhd",
      "entity ss is\nend;\narchitecture t of ss is\n"
      "  signal c : bit := '0';\n"
      "  signal a : bit_vector(3 downto 0) := \"0011\";\n"
      "  signal y : bit_vector(3 downto 0);\n"
      "  function inv(x : bit_vector) return bit_vector is\n"
      "    variable r : bit_vector(x'range);\n  begin\n"
      "    for i in x'range loop\n      r(i) := not x(i);\n    end loop;\n"
      "    return r;\n  end;\n"
      "  procedure tick(signal s : out bit; constant d : in time) is\n"
      "  begin\n    s <= '1';\n    wait for d;\n    s <= '0';\n  end;\n"
      "begin\n  process\n  begin\n    y <= inv(a);\n    tick(c, 2 ns);\n"
      "    wait;\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"    y <= inv__1(a);\n",
        "    begin : vhd2sv_tick_1\n"
        "      automatic longint vhd2sv_tick_1_d = 64'sd2000000;\n"
        "      begin : vhd2sv_tick_1_body\n        c <= 1'b1;\n"
        "        #(vhd2sv_tick_1_d);\n        c <= 1'b0;\n      end\n    end\n",
        "  function automatic logic [3:0] inv__1(input logic [3:0] x);\n"
        "    logic [3:0] r = '0;\n"
        "    for (int i = 3; ((i >= 0) && (i <= 3)); i = (i + (1'b0 ? 1 : "
        "-1)))\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
  EXPECT_EQ(sv.find("tick("), std::string::npos) << sv;
}

// tests/TranslateVhd2SvSubprog: a testbench of subprograms (Surelog
// #5056).  Its expected/ files were written by the translator and checked
// by simulation: nvc 1.23.1 on tb.vhd and Verilator 5.054 --timing on
// expected/tb.sv print the same messages at the same times.
TEST(Translator, Vhd2SvSubprogTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvSubprog";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// std.textio (Surelog #5056): a LINE a string, WRITE appends the image of
// its value (justified in a field), WRITELINE to OUTPUT a $write of the
// line and a new line, to a file a $fwrite; a TEXT file an int descriptor
// of $fopen.
TEST(Translator, TextioWrite) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "tw.vhd",
      "use std.textio.all;\nentity tw is\nend;\narchitecture t of tw is\n"
      "begin\n  process\n    file f : text open write_mode is \"o.txt\";\n"
      "    variable l : line;\n  begin\n"
      "    write(l, 42, right, 5);\n    write(l, true);\n"
      "    write(l, 3.5, digits => 2);\n    writeline(output, l);\n"
      "    write(l, string'(\"x\"));\n    writeline(f, l);\n"
      "    file_close(f);\n    wait;\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"  int f = vhd2sv_fopen(string'(\"o.txt\"), \"w\");\n", "  string l;\n",
        "    l = {l, vhd2sv_justify($sformatf(\"%0d\", 42), 1'b1, 5)};\n",
        "    l = {l, (1'b1 ? string'(\"true\") : string'(\"false\"))};\n",
        "    l = {l, $sformatf(\"%.2f\", 3.5)};\n",
        "    $write(\"%s\\n\", l);\n    l = \"\";\n",
        "    $fwrite(f, \"%s\\n\", l);\n", "    $fclose(f);\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// READLINE a $fgets of the line without its new line; READ of an integer
// takes it off the front of the line, its GOOD whether it did; ENDFILE
// whether a character is left; a READ of no GOOD is an error if it fails.
TEST(Translator, TextioRead) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "tr.vhd",
      "use std.textio.all;\nentity tr is\nend;\narchitecture t of tr is\n"
      "begin\n  process\n    file f : text open read_mode is \"i.txt\";\n"
      "    variable l : line;\n    variable i : integer;\n"
      "    variable ok : boolean;\n  begin\n"
      "    while not endfile(f) loop\n      readline(f, l);\n"
      "      read(l, i, ok);\n      read(l, i);\n    end loop;\n"
      "    wait;\n  end process;\nend;\n",
      sv);
  for (const char* want :
       {"  int f = vhd2sv_fopen(string'(\"i.txt\"), \"r\");\n",
        "    if (fd == 0) $fatal(1, \"cannot open file %s\", name);\n",
        "    while ((!vhd2sv_endfile(f)))\n", "vhd2sv_readline(f, l);\n",
        "vhd2sv_read_int(l, i, ok);\n", "vhd2sv_read_int(l, i, vhd2sv_ok);\n",
        "if (!vhd2sv_ok) $error(\"read failed\");\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// tests/TranslateVhd2SvTextio: a testbench of std.textio (Surelog #5056).
// Its expected/ files were written by the translator and checked by
// simulation: nvc 1.23.1 on tb.vhd and Verilator 5.054 --timing on
// expected/tb.sv, each run by the test's data.txt, print the same messages
// at the same times and write the same tb_out.txt.
TEST(Translator, Vhd2SvTextioTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvTextio";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// Access types (Surelog #5056): a class of one member, v, the value
// designated, and make(x) for new T'(x); a selected name through an
// access value its value's element, checked by chk: a dereference of null
// is an error (LRM 8.3).  A record of an access element is unpacked.
TEST(Translator, AccessTypes) {
  const fs::path d = scratch();
  std::string sv;
  std::string log =
      vhd2sv(d, "ac.vhd",
             "entity ac is\nend;\narchitecture t of ac is\nbegin\n  process\n"
             "    type node;\n    type link is access node;\n"
             "    type node is record\n      v : integer;\n      nxt : link;\n"
             "    end record;\n    variable h : link;\n  begin\n"
             "    h := new node'(1, h);\n    h.v := h.all.v + 1;\n"
             "    if h.nxt = null then\n      deallocate(h);\n    end if;\n"
             "    wait;\n  end process;\nend;\n",
             sv);
  const char* const decls =
      "  typedef class link;\n  typedef struct {\n    int v;\n"
      "    link nxt;\n  } node;\n  class link;\n    node v;\n"
      "    static function link make(input node x);\n";
  for (const char* want :
       {decls, "      if (p == null) $fatal(1, \"null access dereference\");\n",
        "    h = link::make('{1, h});\n",
        "    link::chk(h).v.v = (link::chk(h).v.v + 1);\n",
        "    if ((link::chk(h).v.nxt == null))\n", "      h = null;\n"})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// tests/TranslateVhd2SvAccess: a testbench of access types (Surelog
// #5056).  Its expected/ files were written by the translator and checked
// by simulation: nvc 1.23.1 on tb.vhd and Verilator 5.054 --timing on
// expected/tb.sv print the same messages at the same times.
TEST(Translator, Vhd2SvAccessTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvAccess";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}

// Characters (Surelog #5056): a CHARACTER a byte unsigned, a literal its
// position; a string's element its byte from the left; T'POS a cast, T'VAL
// and T'SUCC checked against the range of T (an error out of it, LRM
// 16.2.2); an enumeration of character literals of escaped identifiers,
// ordered by position.
TEST(Translator, Characters) {
  const fs::path d = scratch();
  std::string sv;
  std::string log = vhd2sv(
      d, "ch.vhd",
      "entity ch is\nend;\narchitecture t of ch is\n"
      "  type dg is ('0', '1', X);\n"
      "  subtype dn is integer range 7 downto 0;\nbegin\n  process\n"
      "    variable c : character;\n    variable s : string(1 to 3);\n"
      "    variable g : dg := '1';\n    variable n : integer;\n  begin\n"
      "    c := 'a';\n    c := s(2);\n    n := character'pos(c);\n"
      "    c := character'val(n);\n    g := dg'succ(g);\n"
      "    n := dn'leftof(3);\n"
      "    if g > '0' and c < 'z' then\n      report \"r\";\n    end if;\n"
      "    wait;\n  end process;\nend;\n",
      sv);
  const char* const check =
      "    if (v < lo || v > hi) $fatal(1, \"value %0d outside of range %0d "
      "to %0d\", v, lo, hi);\n";
  for (const char* want :
       {"typedef enum logic [1:0] {\\'0' , \\'1' , X} dg;\n",
        "  byte unsigned c;\n", "    c = 8'd97;\n", "    c = s[(2) - 1];\n",
        "    n = int'(c);\n", "    c = 8'(vhd2sv_in_range(n, 0, 255));\n",
        "    g = dg'(vhd2sv_in_range(int'(g) + 1, 0, 2));\n",
        "    n = vhd2sv_in_range((3) + 1, 0, 7);\n",
        "((int'(g) > int'(\\'0' )) && (c < 8'd122))", check})
    EXPECT_NE(sv.find(want), std::string::npos) << want << "\n" << sv << log;
}

// tests/TranslateVhd2SvChar: a testbench of characters and scalar
// attributes (Surelog #5056).  Its expected/ files were written by the
// translator and checked by simulation: nvc 1.23.1 on tb.vhd and Verilator
// 5.054 --timing on expected/tb.sv print the same messages at the same
// times.
TEST(Translator, Vhd2SvCharTestbench) {
  const fs::path d = scratch();
  const fs::path out = d / "out";
  const fs::path src =
      fs::path(SURELOG_SOURCE_DIR) / "tests" / "TranslateVhd2SvChar";
  std::string log;
  run(d,
      "-parse -vhd2sv -o \"" + out.string() + "\" \"" +
          (src / "tb.vhd").string() + "\"",
      log);
  for (const char* f : {"tb.sv", "translated.f"}) {
    SCOPED_TRACE(f);
    ASSERT_TRUE(fs::exists(out / f)) << log;
    EXPECT_EQ(readFile(out / f), readFile(src / "expected" / f));
  }
}
