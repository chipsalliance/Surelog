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

/*
 * File:   Translator.cpp
 *
 * The driver of -vhd2sv / -sv2vhd: maps each source file to its output
 * file, copies or translates it, and writes the file list.
 */

#include "Surelog/Translate/Translator.h"

#include <uhdm/uhdm.h>
#include <uhdm/vpi_uhdm.h>

#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

#include "Surelog/CommandLine/CommandLineParser.h"
#include "Surelog/Common/FileSystem.h"
#include "Surelog/ErrorReporting/Error.h"
#include "Surelog/ErrorReporting/ErrorContainer.h"
#include "Surelog/ErrorReporting/ErrorDefinition.h"
#include "Surelog/ErrorReporting/Location.h"
#include "Surelog/SourceCompile/SymbolTable.h"
#include "Surelog/Translate/SvToVhdl.h"
#include "Surelog/Translate/VhdlToSv.h"

namespace SURELOG {

namespace fs = std::filesystem;

namespace {

fs::path canon(const fs::path& p) {
  std::error_code ec;
  fs::path c = fs::weakly_canonical(p, ec);
  return ec ? p : c;
}

// The deepest directory holding every path.
fs::path commonDir(const std::vector<fs::path>& files) {
  if (files.empty()) return fs::current_path();
  fs::path common = files.front().parent_path();
  for (const fs::path& f : files) {
    fs::path d = f.parent_path();
    fs::path r;
    auto a = common.begin(), b = d.begin();
    for (; a != common.end() && b != d.end() && *a == *b; ++a, ++b) r /= *a;
    common = r;
  }
  return common;
}

bool readFile(const fs::path& p, std::string& out) {
  std::ifstream in(p, std::ios::binary);
  if (!in) return false;
  std::ostringstream s;
  s << in.rdbuf();
  out = s.str();
  return true;
}

bool writeFile(const fs::path& p, const std::string& text) {
  std::error_code ec;
  fs::create_directories(p.parent_path(), ec);
  std::ofstream out(p, std::ios::binary);
  if (!out) return false;
  out << text;
  return static_cast<bool>(out);
}

}  // namespace

bool translateDesign(CommandLineParser* clp, ErrorContainer* errors,
                     SymbolTable* symbols, const PLI_UINT32* h) {
  FileSystem* const fileSystem = FileSystem::getInstance();
  auto report = [&](ErrorDefinition::ErrorType type, PathId file, uint32_t line,
                    uint32_t col, const std::string& text) {
    Location loc(file, line, col, symbols->registerSymbol(text));
    Error err(type, loc);
    errors->addError(err);
  };
  const bool toSv = clp->translateTarget() ==
                    CommandLineParser::TranslateTarget::SystemVerilog;
  if (!clp->outputDirExplicit()) {
    Location loc(symbols->registerSymbol(toSv ? "-vhd2sv needs -o <dir>"
                                              : "-sv2vhd needs -o <dir>"));
    Error err(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, loc);
    errors->addError(err);
    return false;
  }
  if (h == nullptr) return false;
  const UHDM::design* d = (const UHDM::design*)((const uhdm_handle*)h)->object;
  const fs::path outDir =
      canon(fileSystem->toPlatformAbsPath(clp->getOutputDirId()));

  // The sources, in command line order.
  std::vector<PathId> ids;
  ids.reserve(clp->getSourceFiles().size() + clp->getLibraryFiles().size());
  for (PathId id : clp->getSourceFiles()) ids.push_back(id);
  for (PathId id : clp->getLibraryFiles()) ids.push_back(id);
  std::vector<fs::path> paths;
  paths.reserve(ids.size());
  for (PathId id : ids)
    paths.push_back(canon(fileSystem->toPlatformAbsPath(id)));
  const fs::path root = commonDir(paths);

  // The files an error was reported in: not translated.
  std::set<fs::path> failed;
  for (const Error& e : errors->getErrors()) {
    const auto& info = ErrorDefinition::getErrorInfoMap();
    auto it = info.find(e.getType());
    if (it == info.end()) continue;
    const ErrorDefinition::ErrorSeverity sev = it->second.m_severity;
    if (sev != ErrorDefinition::ERROR && sev != ErrorDefinition::FATAL &&
        sev != ErrorDefinition::SYNTAX)
      continue;
    for (const Location& l : e.getLocations())
      if (l.m_fileId)
        failed.insert(canon(fileSystem->toPlatformAbsPath(l.m_fileId)));
  }

  // The files that hold packages and no module: first in translated.f,
  // as SystemVerilog compiles a package before its use (VHDL analysis
  // order may differ from the command line's).
  std::set<fs::path> pkgFiles, modFiles;
  if (d->AllPackages())
    for (const UHDM::package* p : *d->AllPackages())
      if (!p->VpiFile().empty())
        pkgFiles.insert(canon(fs::path(std::string(p->VpiFile()))));
  if (d->AllModules())
    for (const UHDM::module_inst* m : *d->AllModules())
      if (!m->VpiFile().empty())
        modFiles.insert(canon(fs::path(std::string(m->VpiFile()))));
  std::string pkgList;

  VhdlToSv vhdl(d);
  SvToVhdl sv(d);
  // The functions the VHDL translations call: compiled first.
  if (!toSv) {
    if (!writeFile(outDir / "sv2vhd_pkg.vhd", SvToVhdl::supportPackage())) {
      Location loc(symbols->registerSymbol(
          (outDir / "sv2vhd_pkg.vhd").string() + " cannot be written"));
      Error err(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, loc);
      errors->addError(err);
      return false;
    }
    pkgList += "sv2vhd_pkg.vhd\n";
  }
  bool ok = true;
  std::vector<std::pair<fs::path, std::string>> fileEntries;
  std::set<fs::path> written;
  for (size_t k = 0; k < ids.size(); k++) {
    const fs::path& src = paths[k];
    const bool isVhdl = clp->isVhdlFile(ids[k]);
    fs::path rel = src.lexically_relative(root);
    fs::path dst = outDir / rel;
    if (isVhdl == toSv) dst.replace_extension(toSv ? ".sv" : ".vhd");
    if (canon(dst) == src) {
      report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
             dst.string() + " is the source itself: give another -o");
      ok = false;
      continue;
    }
    if (!written.insert(dst).second) {
      report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
             dst.string() + " is the output of two sources");
      ok = false;
      continue;
    }
    std::string text;
    if (isVhdl != toSv) {
      // Already in the target language: copied.
      if (!readFile(src, text)) {
        report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
               src.string() + " cannot be read");
        ok = false;
        continue;
      }
    } else {
      if (failed.count(src)) {
        report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
               dst.string() + " (errors are reported in its source)");
        ok = false;
        continue;
      }
      text = toSv ? "// Translated from VHDL by Surelog -vhd2sv: " +
                        rel.generic_string() + "\n"
                  : "-- Translated from SystemVerilog by Surelog -sv2vhd: " +
                        rel.generic_string() + "\n";
      bool refused = false;
      // A translate_off / synthesis_off region: the model of synthesis
      // leaves it out, a simulator keeps it, and the comment cannot follow
      // the translation into an expression.
      std::string source;
      if (readFile(src, source)) {
        uint32_t line = 1;
        size_t pos = 0;
        while (pos < source.size()) {
          size_t eol = source.find('\n', pos);
          if (eol == std::string::npos) eol = source.size();
          std::string l = source.substr(pos, eol - pos);
          const size_t dash = l.find(toSv ? "--" : "//");
          if (dash != std::string::npos) {
            std::string c = l.substr(dash + 2);
            for (char& ch : c)
              ch = static_cast<char>(
                  std::tolower(static_cast<unsigned char>(ch)));
            if (c.find("translate_off") != std::string::npos ||
                c.find("synthesis_off") != std::string::npos ||
                c.find("synthesis off") != std::string::npos ||
                c.find("translate off") != std::string::npos) {
              report(ErrorDefinition::UHDM_TRANSLATE_UNSUPPORTED, ids[k], line,
                     static_cast<uint32_t>(dash + 1),
                     "synthesis pragma " + l.substr(dash) +
                         " (the region it marks would not be told apart)");
              refused = true;
              break;
            }
          }
          pos = eol + 1;
          line++;
        }
      }
      std::vector<SvToVhdl::Note> notes;
      auto refusal = [&](const UHDM::BaseClass* at, const std::string& what) {
        PathId f = fileSystem->toPathId(at->VpiFile(), symbols);
        report(ErrorDefinition::UHDM_TRANSLATE_UNSUPPORTED, f, at->VpiLineNo(),
               at->VpiColumnNo(), what);
        refused = true;
      };
      if (toSv) {
        for (const UHDM::BaseClass* u : vhdl.unitsOf(src)) {
          try {
            // The support package of -sv2vhd translates to nothing.
            if (std::string t = vhdl.translate(u); !t.empty()) text += "\n" + t;
          } catch (const VhdlToSv::Refusal& r) {
            refusal(r.at ? r.at : u, r.what);
          }
        }
      } else {
        for (const UHDM::BaseClass* u : sv.unitsOf(src)) {
          try {
            // A package of no function translates to nothing.
            if (std::string t = sv.translate(u); !t.empty()) text += "\n" + t;
            for (const SvToVhdl::Note& n : sv.notes()) notes.push_back(n);
          } catch (const SvToVhdl::Refusal& r) {
            refusal(r.at ? r.at : u, r.what);
          }
        }
      }
      if (refused) {
        report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
               dst.string());
        ok = false;
        continue;
      }
      for (const SvToVhdl::Note& n : notes)
        report(ErrorDefinition::UHDM_TRANSLATE_DROPPED,
               fileSystem->toPathId(n.at->VpiFile(), symbols),
               n.at->VpiLineNo(), n.at->VpiColumnNo(), n.what);
    }
    if (!writeFile(dst, text)) {
      report(ErrorDefinition::UHDM_TRANSLATE_NOT_WRITTEN, ids[k], 0, 0,
             dst.string() + " cannot be written");
      ok = false;
      continue;
    }
    report(ErrorDefinition::UHDM_TRANSLATE_WRITTEN, ids[k], 0, 0,
           dst.string() + (isVhdl != toSv ? " (copied)" : ""));
    const std::string line =
        dst.lexically_relative(outDir).generic_string() + "\n";
    if (pkgFiles.count(src) && !modFiles.count(src))
      pkgList += line;
    else
      fileEntries.emplace_back(src, line);
  }
  // A file instantiating a module of another, or calling the functions
  // outside any module (of `$unit`) of another: after it (VHDL analyses an
  // entity before its instances), the order of the command line kept
  // otherwise.
  std::string fileList;
  std::map<fs::path, size_t> at;
  for (size_t i = 0; i < fileEntries.size(); i++) at[fileEntries[i].first] = i;
  std::vector<int> state(fileEntries.size(), 0);  // 1 open, 2 done
  std::function<void(size_t)> visit = [&](size_t i) {
    if (state[i] == 2) return;
    if (state[i] == 1) {
      report(ErrorDefinition::UHDM_TRANSLATE_UNSUPPORTED,
             fileSystem->toPathId(fileEntries[i].first.string(), symbols), 0, 0,
             "files that depend on each other (by an instance or a call "
             "of a function declared outside a module): no order of "
             "analysis");
      ok = false;
      return;
    }
    state[i] = 1;
    if (const auto u = sv.unitUses().find(fileEntries[i].first);
        u != sv.unitUses().end())
      for (const fs::path& d : u->second)
        if (const auto j = at.find(d); j != at.end() && j->second != i)
          visit(j->second);
    state[i] = 2;
    fileList += fileEntries[i].second;
  };
  for (size_t i = 0; i < fileEntries.size(); i++) visit(i);
  if (!writeFile(outDir / "translated.f", pkgList + fileList)) ok = false;
  return ok;
}

}  // namespace SURELOG
