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
