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

#include "Surelog/SourceCompile/VhdlParseFile.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <memory>
#include <string>
#include <string_view>

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PathId.h"
#include "Surelog/Common/PlatformFileSystem.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/Utils/StringUtils.h"

namespace SURELOG {

namespace fs = std::filesystem;

namespace {
class TestFileSystem : public PlatformFileSystem {
 public:
  explicit TestFileSystem(const fs::path& wd) : PlatformFileSystem(wd) {
    FileSystem::setInstance(this);
  }
};

struct ParseResult {
  bool ok = false;
  uint32_t syntaxErrors = 0;
  uint32_t reportedSyntax = 0;
};

ParseResult parseText(std::string_view text) {
  const fs::path dir = testing::TempDir();
  const fs::path file =
      dir /
      StrCat(testing::UnitTest::GetInstance()->current_test_info()->name(), "-",
             std::chrono::steady_clock::now().time_since_epoch().count(),
             ".vhd");
  std::unique_ptr<TestFileSystem> fileSystem(new TestFileSystem(dir));
  std::unique_ptr<SymbolTable> symbols(new SymbolTable);
  std::unique_ptr<ErrorContainer> errors(new ErrorContainer(symbols.get()));
  // Messages are formatted against a command line; the definitions are what
  // the error statistics count by.
  std::unique_ptr<CommandLineParser> clp(
      new CommandLineParser(errors.get(), symbols.get()));
  errors->registerCmdLine(clp.get());
  ErrorDefinition::init();
  const PathId fileId = fileSystem->toPathId(file.string(), symbols.get());
  EXPECT_TRUE(fileSystem->writeContent(fileId, text));

  ParseResult r;
  VhdlParseFile parser(fileId, symbols.get(), errors.get());
  r.ok = parser.parse();
  r.syntaxErrors = parser.getSyntaxErrorCount();
  r.reportedSyntax = errors->getErrorStats().nbSyntax;
  EXPECT_NE(parser.getTree(), nullptr);
  fileSystem->remove(fileId);
  return r;
}
}  // namespace

TEST(VhdlParseFile, ToolDirectives) {
  // Conditional analysis: the text left out is blanked, line for line.
  const std::string src =
      "a\n`if TOOL_TYPE = \"SIMULATION\" then\nb\n`elsif VHDL_VERSION >= "
      "\"2008\" and not (TOOL_NAME = \"x\") then\nc\n`else\nd\n`end if\ne\n";
  const std::string out = VhdlParseFile::applyToolDirectives(src);
  EXPECT_EQ(out.size(), src.size());
  EXPECT_EQ(std::count(out.begin(), out.end(), '\n'),
            std::count(src.begin(), src.end(), '\n'));
  std::string kept;
  for (char c : out)
    if (c != ' ' && c != '\n') kept.push_back(c);
  EXPECT_EQ(kept, "ace");
  // Nested, in a branch that is not taken.
  EXPECT_EQ(VhdlParseFile::applyToolDirectives(
                "`if TOOL_NAME = \"none\" then\n`if VHDL_VERSION = "
                "\"2019\" then\nx\n`end\n`else\ny\n`end\n")
                .find('x'),
            std::string::npos);
  EXPECT_EQ(VhdlParseFile::applyToolDirectives("no directive"), "no directive");
}

TEST(VhdlParseFileTest, Latin1IsConvertedToUtf8) {
  EXPECT_EQ(VhdlParseFile::toUtf8("abc"), "abc");
  EXPECT_EQ(VhdlParseFile::toUtf8("\xA9 2008"), "\xC2\xA9 2008");  // (c)
  EXPECT_EQ(VhdlParseFile::toUtf8("\xC2\xA9"), "\xC2\xA9");  // already UTF-8
}

TEST(VhdlParseFileTest, ParsesVhdl2019) {
  const ParseResult r = parseText(R"(
library ieee;
use ieee.std_logic_1164.all;

package bus_pkg is
  type bus_t is record
    req  : std_logic;
    data : std_logic_vector(7 downto 0);
    ack  : std_logic;
  end record;
  view master of bus_t is          -- 2019 mode view
    req, data : out;
    ack       : in;
  end view;
  alias slave is master'converse;
  type empty_t is record           -- 2019 empty record
  end record;
  function f(x : integer) return rv of integer;  -- 2019 return identifier
end package;

package body bus_pkg is
  function f(x : integer) return rv of integer is
  begin
    return 1 when x > 0 else 0;    -- 2019 conditional return
  end function;
end package body;

library ieee;
use ieee.std_logic_1164.all;
use work.bus_pkg.all;

entity counter is
  generic (
    W : natural := 8;              -- 2019 trailing semicolon
  );
  port (
    clk : in std_logic;
    b   : view master;             -- 2019 mode-view port
    q   : out std_logic_vector(W - 1 downto 0)
  );
end entity;

architecture rtl of counter is
  signal cnt : std_logic_vector(W - 1 downto 0);
begin
  process (clk)
  begin
    if rising_edge(clk) then
      blk : block                  -- 2019 sequential block
        variable v : integer := 0;
      begin
        v := v + 1;
      end block blk;
    end if;
  end process;
  q <= cnt;
end architecture;
)");
  EXPECT_TRUE(r.ok);
  EXPECT_EQ(r.syntaxErrors, 0);
  EXPECT_EQ(r.reportedSyntax, 0);
}

TEST(VhdlParseFileTest, PslWordsAreIdentifiers) {
  // Outside of a PSL construct every PSL word is an ordinary identifier,
  // and so are the four VHDL-2008 reserved for PSL.
  const ParseResult r = parseText(R"(
entity clock is
  port ( always, never, eventually : in bit;
         before, abort, within : in bit_vector(3 downto 0);
         cover, assume, restrict, fairness, strong : out bit );
end entity;
architecture default of clock is
  signal next_a, next_e, next_event, next_event_a, next_event_e : bit;
  signal sync_abort, async_abort, inherit, vprop, vmode : bit;
  signal assume_guarantee, restrict_guarantee : bit;
  signal property, sequence, vunit : bit;
  signal prev, stable, rose, fell, onehot, onehot0 : bit;
  constant inf : integer := 3;
  type t is (clock, before);
  function until_now (abort : bit) return bit is
    variable cover : bit := abort;
  begin
    return cover;
  end function;
begin
  cover <= always and never;
  assume <= before(0) when abort'length = 4 else within(inf);
  restrict <= until_now(abort => eventually);
  strong <= '1' when before = "0000" else '0';
  cover : process (always)
    variable default : character := '!';
  begin
    fairness <= next_a xor next_event;
    assert always = '1' report "always" severity note;
    assert default = '!' or default = '{' or default = '}';
  end process cover;
  assert never = '0' report "never";
  assert (always and never) = '0' severity warning;
  postponed assert always'event or never = '1';
  property <= sequence and vunit;
  vprop <= prev or stable or rose or fell or onehot or onehot0;
end architecture default;
)");
  EXPECT_TRUE(r.ok);
  EXPECT_EQ(r.syntaxErrors, 0);
}

TEST(VhdlParseFileTest, ParsesPsl) {
  // Declarations in the declarative and the statement part, every
  // directive, labelled or not, and the temporal and SERE operators.
  const ParseResult r = parseText(R"(
entity e is
  port ( clk, rst, req, ack, busy, a, b, c : in bit;
         d : in bit_vector(3 downto 0) );
  default clock is rising_edge(clk);
begin
  assert always (req -> next ack);
  cover {req; ack};
end entity;
architecture rtl of e is
  default clock is rising_edge(clk);
  sequence s_req is {req; busy[*2]};
  sequence s_par (boolean x; sequence y) is {x; y};
  property p_ack is always (req -> next ack);
  property p_par (boolean x, y) is always {x} |=> {y};
begin
  default Clock is clk'event and clk = '1';
  property p_late is never {req; ack; req};
  a01 : assert always (req -> next ack);
  a02 : assert always (req -> next[2] (ack)) abort rst;
  a03 : assert never {req; ack};
  a04 : assert always {req; busy[*1 to inf]} |=> {ack} @ falling_edge(clk);
  a05 : assume always req -> (busy until_ ack);
  a06 : assert always (req -> eventually! ack) sync_abort rst = '1'
        @rising_edge(clk);
  a07 : assert p_ack report "p_ack failed" severity error;
  a08 : assert always s_par(req, s_req) |-> stable(d) and prev(d, 2) = d;
  a09 : assert always (a -> next (b before a)) async_abort c;
  a10 : assert always (a -> next_e[3 to 5] (b));
  a11 : assert always ((a and d = x"4") -> next_event_a(c)[1 to 3](b));
  a12 : assert always (a -> next_event(b)(c)) and (b -> next_a![1 to 2] (c));
  a13 : assert always a <-> b;
  a14 : assert always (a -> (b until! c)) or (a -> (b before!_ c));
  a15 : assert always {a; b[->2 to 3]; c[=1]; {b : c} | {b && c}} |-> rose(a);
  a16 : assert (always a -> {b within {c; c}}!) @ rising_edge(clk);
  a17 : assert never (a = '1')[*3];
  a18 : assert always {a} |=> {not b[*]; b[+]; [*2]; {a} & {b}};
  c01 : cover {req; [*]; ack} report "covered";
  cover s_req;
  r01 : restrict {rst; not rst[+]}[*1];
  assume_guarantee always not (a and b);
  restrict_guarantee {rst};
  fairness req;
  strong fairness req, ack;
  blk : block
    property p_blk is always a;
  begin
    assume p_blk;
  end block;
  gen : for i in 0 to 3 generate
    g01 : assert always d(i) -> next not d(i);
  end generate;
  v01 : assert req = '1' report "plain" severity note;
end architecture;
)");
  EXPECT_TRUE(r.ok);
  EXPECT_EQ(r.syntaxErrors, 0);
}

TEST(VhdlParseFileTest, ParsesPslVerificationUnits) {
  const ParseResult r = parseText(R"(
library ieee;
use ieee.std_logic_1164.all;
vunit v0 {
  sequence s (boolean x) is {x; x};
}
vunit v1 (e(rtl)) {
  inherit v0;
  signal cnt : natural;
  default clock is rising_edge(clk);
  count : process (clk) begin
    if rising_edge(clk) then cnt <= cnt + 1; end if;
  end process;
  a1 : assert always cnt < 10 abort rst;
  assume always s(req) |=> ack;
}
vprop vp (e) {
  cover {req};
}
vmode vm {
  inherit v0, v1;
}
)");
  EXPECT_TRUE(r.ok);
  EXPECT_EQ(r.syntaxErrors, 0);
}

TEST(VhdlParseFileTest, PslSyntaxErrorsAreReported) {
  // A PSL operator is none of VHDL's: outside of a property it is an error.
  for (const char* stmt :
       {"b <= a -> a;", "p : process begin assert always a; end process;",
        "assert always (a -> );", "cover {a; };", "b <= {a};",
        "assert a until;"}) {
    const ParseResult r = parseText(StrCat(R"(
entity e is
  port ( a : in bit; b : out bit );
end entity;
architecture rtl of e is
begin
  )",
                                           stmt, R"(
end architecture;
)"));
    EXPECT_FALSE(r.ok) << stmt;
    EXPECT_GT(r.syntaxErrors, 0) << stmt;
  }
}

TEST(VhdlParseFileTest, ReportsSyntaxErrors) {
  const ParseResult r = parseText(R"(
entity e is
  port ( a : in bit );
end entity;
architecture rtl of e is
begin
  b <= a and ;
end architecture;
)");
  EXPECT_FALSE(r.ok);
  EXPECT_GT(r.syntaxErrors, 0);
  EXPECT_EQ(r.reportedSyntax, r.syntaxErrors);
}

}  // namespace SURELOG
