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

// surelog-mcp: one compiled design held in memory, its source view indexed
// for navigation queries, and the in-memory edits waiting for a recompile.
// See docs/mcp.md.

#ifndef SURELOG_MCP_DESIGNSESSION_H
#define SURELOG_MCP_DESIGNSESSION_H
#pragma once

#include <uhdm/uhdm.h>

#include <cstdint>
#include <deque>
#include <filesystem>
#include <map>
#include <memory>
#include <nlohmann/json.hpp>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace SURELOG {
class CommandLineParser;
class ErrorContainer;
class SymbolTable;
struct scompiler;
}  // namespace SURELOG

namespace SURELOG::mcp {

using json = nlohmann::ordered_json;

// A tool error: reported to the client as an `isError` result.
struct ToolError {
  std::string message;
};

// One node of the elaborated hierarchy: an instance or a generate scope.
struct InstNode {
  std::string path;  // "top.u_fast", "top.g[0].u"
  std::string name;  // the last component
  std::string kind;  // "instance", "generate", "interface"
  const UHDM::any* obj = nullptr;
  const UHDM::any* array = nullptr;  // a generate scope's gen_scope_array
  InstNode* parent = nullptr;
  // The instance that owns this node's signals: itself, or for a generate
  // scope the enclosing instance.
  InstNode* owner = nullptr;
  std::vector<InstNode*> children;
};

// What a revision looked like, kept after it is shut down so a recompile can
// say what changed.
struct InstSnapshot {
  std::string definition, language, library, architecture;
  std::map<std::string, std::string> params;  // name -> value
  std::map<std::string, json> ports;          // name -> {bounds, actual, ...}
};
using Snapshot = std::map<std::string, InstSnapshot>;

// One edit to one file: replace [start, end) by `text`.
struct Edit {
  std::string file;  // physical path
  uint32_t start = 0;
  uint32_t end = 0;
  std::string text;
};

// One compilation: Surelog's state, the UHDM design and its indexes.
struct Revision {
  int id = 0;
  std::unique_ptr<SymbolTable> symbols;
  std::unique_ptr<ErrorContainer> errors;
  std::unique_ptr<CommandLineParser> clp;
  scompiler* compiler = nullptr;
  const UHDM::design* design = nullptr;
  const UHDM::source_view* view = nullptr;
  double seconds = 0;  // wall time of the compile

  std::unordered_map<const UHDM::any*, std::vector<const UHDM::source_link*>>
      links;
  std::unordered_map<const UHDM::source_node*,
                     std::vector<const UHDM::source_link*>>
      nodeLinks;
  std::deque<InstNode> nodes;
  std::map<std::string, InstNode*> byPath;
  std::map<std::string, InstNode*> byPathLower;
  std::vector<InstNode*> tops;
  std::map<std::string, const UHDM::instance*> defs;      // "vreg" -> def
  std::map<std::string, const UHDM::source_file*> files;  // physical path
  mutable std::map<const UHDM::source_file*, std::vector<uint32_t>> lines;
  // Instances by the source node of their instantiation: generate siblings
  // share one.  Built on first use.
  mutable std::map<const UHDM::source_node*, std::vector<const InstNode*>>
      byInstanceNode;

  Revision();
  ~Revision();
};

class DesignSession {
 public:
  DesignSession();
  ~DesignSession();

  // Milestone 1: compile and navigate.
  json loadDesign(const json& args);
  json listTops(const json& args);
  json hierarchy(const json& args);
  json instance(const json& args);
  json find(const json& args);
  json declaration(const json& args);
  json connectivity(const json& args, std::string_view mode);
  json source(const json& args);
  json objectAt(const json& args);
  json diagnostics(const json& args);
  json files(const json& args);

  // Milestone 2: edit and recompile.
  json previewEdit(const json& args);
  json applyEdit(const json& args);
  json recompile(const json& args);

 private:
  // Compilation.
  std::unique_ptr<Revision> compile(double* seconds);
  void index(Revision& r);
  void checkRevision(const json& args) const;
  const Revision& rev() const;
  json withRevision(json result) const;

  // Spans.
  json spanJson(const UHDM::source_file* f, uint32_t start, uint32_t end) const;
  json nodeSpan(const UHDM::source_node* n) const;
  std::string relName(std::string_view physical) const;
  const UHDM::source_file* fileByName(std::string_view name) const;
  std::string_view nodeText(const UHDM::source_node* n) const;
  std::string clip(std::string_view text, size_t max = 160) const;
  std::pair<uint32_t, uint32_t> lineCol(const UHDM::source_file* f,
                                        uint32_t offset) const;
  int64_t offsetOf(const UHDM::source_file* f, int64_t line, int64_t col) const;

  // Links.
  const std::vector<const UHDM::source_link*>& linksOf(
      const UHDM::any* o) const;
  const UHDM::source_link* bestLink(const UHDM::any* o,
                                    std::string_view instPath = {},
                                    int role = 0) const;
  const UHDM::source_node* instanceNode(const InstNode* n) const;
  std::vector<const InstNode*> sharingText(const InstNode* n) const;
  const UHDM::source_node* definitionNode(std::string_view defName) const;
  std::vector<const UHDM::source_node*> architectureNodes(
      std::string_view entity) const;

  // Hierarchy.
  InstNode* resolve(std::string_view path) const;
  std::pair<InstNode*, std::string> resolveMember(std::string_view path) const;
  json nodeSummary(const InstNode* n, bool withSpan = true) const;
  json hierarchyJson(const InstNode* n, int depth, int& budget) const;
  static std::string fullName(const InstNode* n);

  // Instances.
  json paramsOf(const InstNode* n) const;
  json portsOf(const InstNode* n, size_t limit) const;
  json boundsOf(const UHDM::any* obj) const;

  std::unique_ptr<Revision> m_rev;
  std::vector<std::string> m_args;  // the user's command line
  std::filesystem::path m_cwd;
  std::filesystem::path m_outDir;
  int m_nextId = 1;
  // Edited files, held in memory: physical path -> bytes.  Compiles read
  // them through the overlay file system instead of the disk.
  std::map<std::string, std::string> m_overlay;
  // Files edited since the current revision was compiled.
  std::set<std::string> m_dirty;
  double m_firstSeconds = 0;  // the load_design compile

  // Edits.
  std::string physicalOf(const UHDM::source_file* f) const;
  std::string currentContent(const std::string& physical) const;
  std::vector<Edit> parseEdits(const json& args, json& conflicts,
                               std::map<std::string, std::string>& after) const;
  json impactOf(const Edit& e) const;
  json diagnosticCounts() const;
  json editedSource(const json& args, const std::string& physical) const;
  Snapshot snapshot() const;
  json diffSnapshots(const Snapshot& before, const Snapshot& after) const;
};

}  // namespace SURELOG::mcp

#endif  // SURELOG_MCP_DESIGNSESSION_H
