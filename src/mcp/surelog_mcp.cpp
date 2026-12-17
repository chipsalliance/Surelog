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

// surelog-mcp: a Model Context Protocol server over stdio (JSON-RPC 2.0, one
// message per line).  It compiles a SystemVerilog / VHDL / mixed design with
// Surelog, keeps it in memory, and answers navigation queries through the
// design's source view.  See docs/mcp.md.

#include <unistd.h>

#include <cstdio>
#include <exception>
#include <functional>
#include <iostream>
#include <map>
#include <string>

#include "DesignSession.h"
#include "Surelog/ErrorReporting/Waiver.h"

namespace SURELOG::mcp {
namespace {

constexpr const char* kServerName = "surelog-mcp";
constexpr const char* kServerVersion = "0.1.0";

struct Tool {
  const char* name;
  const char* description;
  json schema;
  std::function<json(DesignSession&, const json&)> run;
};

json obj(std::initializer_list<std::pair<const std::string, json>> props,
         std::initializer_list<const char*> required = {}) {
  json s{{"type", "object"}, {"properties", json::object()}};
  for (const auto& [k, v] : props) s["properties"][k] = v;
  if (required.size() != 0) {
    s["required"] = json::array();
    for (const char* r : required) s["required"].push_back(r);
  }
  return s;
}

json str(const char* d) { return {{"type", "string"}, {"description", d}}; }
json num(const char* d) { return {{"type", "integer"}, {"description", d}}; }
const json kRevision =
    str("optional: the revision this call's handles come from (e.g. \"r2\"); a "
        "stale revision is refused instead of answered from the new design");

std::vector<Tool> tools() {
  std::vector<Tool> t;
  t.push_back(
      {"load_design",
       "Compile a SystemVerilog / VHDL / mixed design with Surelog (parse + "
       "elaboration, source view on) and keep it in memory. Give the Surelog "
       "command line as 'args' (files, -top, -D, +incdir+, -map, --work=, "
       "-vhdlcond, ...) or a .f file. Returns the tops, a diagnostics summary "
       "and the revision id every later result carries.",
       obj({{"args",
             {{"type", "array"},
              {"items", {{"type", "string"}}},
              {"description", "Surelog command-line arguments"}}},
            {"file_list", str("a Surelog .f file (same as args [-f, file])")},
            {"cwd", str("directory relative paths are resolved from")}}),
       [](DesignSession& s, const json& a) { return s.loadDesign(a); }});
  t.push_back({"list_tops", "The top-level instances of the elaborated design.",
               obj({{"revision", kRevision}}),
               [](DesignSession& s, const json& a) { return s.listTops(a); }});
  t.push_back(
      {"hierarchy",
       "The elaborated instance tree (SV modules, VHDL entities, generate "
       "scopes) with definition, language, library, VHDL architecture and the "
       "instance's source span.",
       obj({{"path", str("instance path to start from (default: the tops)")},
            {"depth", num("levels below the start (default 3)")},
            {"limit", num("maximum nodes (default 200)")},
            {"revision", kRevision}}),
       [](DesignSession& s, const json& a) { return s.hierarchy(a); }});
  t.push_back(
      {"instance",
       "One instance: its definition (language, library, architecture, "
       "spans), parameters / generics (written default, override text, "
       "evaluated value, default / overridden / relayed), ports (direction, "
       "declaration, written range, effective bounds) and the connection "
       "written at the instance (formal -> actual text with its span).",
       obj({{"path", str("instance path, e.g. top.u_fast")},
            {"limit", num("maximum ports (default 100)")},
            {"revision", kRevision}},
           {"path"}),
       [](DesignSession& s, const json& a) { return s.instance(a); }});
  t.push_back(
      {"find",
       "Search definitions, instances, signals, ports and parameters by "
       "regular expression (case-insensitive).",
       obj({{"pattern", str("ECMAScript regular expression")},
            {"kind",
             {{"type", "string"},
              {"enum",
               {"any", "definition", "instance", "signal", "port",
                "parameter"}}}},
            {"limit", num("maximum matches (default 50)")},
            {"revision", kRevision}},
           {"pattern"}),
       [](DesignSession& s, const json& a) { return s.find(a); }});
  t.push_back(
      {"declaration",
       "Where an instance, signal, port, parameter or definition is declared: "
       "name span, declaration span and text, written range, effective "
       "bounds, value.",
       obj({{"path", str("hierarchical path (top.u_fast.d), instance path or "
                         "definition name")},
            {"revision", kRevision}},
           {"path"}),
       [](DesignSession& s, const json& a) { return s.declaration(a); }});
  const json sigArgs = obj({{"path", str("signal path, e.g. top.u_fast.d")},
                            {"limit", num("maximum entries per list")},
                            {"revision", kRevision}},
                           {"path"});
  t.push_back(
      {"references",
       "Every use of a signal in its scope: drivers (assignment left-hand "
       "sides, child outputs, the parent's actual for an input port), loads "
       "(reads, child inputs) and sensitivity / clock tests, each with spans. "
       "'complete' is false when something opaque was crossed.",
       sigArgs, [](DesignSession& s, const json& a) {
         return s.connectivity(a, "references");
       }});
  t.push_back({"drivers", "The drivers of a signal (see references).", sigArgs,
               [](DesignSession& s, const json& a) {
                 return s.connectivity(a, "drivers");
               }});
  t.push_back({"loads", "The loads of a signal (see references).", sigArgs,
               [](DesignSession& s, const json& a) {
                 return s.connectivity(a, "loads");
               }});
  t.push_back(
      {"source",
       "Original bytes of a design file: a byte range [start, end) or lines "
       "[line, end_line]. Returns the content hash an edit must quote.",
       obj({{"file", str("file name or path")},
            {"start", num("byte offset")},
            {"end", num("byte offset (exclusive)")},
            {"line", num("first line (1-based)")},
            {"end_line", num("last line (inclusive)")},
            {"max_bytes", num("cap on returned text (default 16384)")},
            {"revision", kRevision}},
           {"file"}),
       [](DesignSession& s, const json& a) { return s.source(a); }});
  t.push_back({"object_at",
               "The source nodes covering a position (innermost first) and the "
               "design objects, folded and elaborated, linked to them.",
               obj({{"file", str("file name or path")},
                    {"line", num("1-based line")},
                    {"col", num("1-based column (bytes)")},
                    {"offset", num("byte offset, instead of line / col")},
                    {"limit", num("maximum objects (default 20)")},
                    {"revision", kRevision}},
                   {"file"}),
               [](DesignSession& s, const json& a) { return s.objectAt(a); }});
  t.push_back(
      {"diagnostics", "Surelog's errors and warnings, with locations.",
       obj({{"severity",
             {{"type", "string"},
              {"enum", {"error", "warning", "note", "all"}},
              {"description", "minimum severity (default warning)"}}},
            {"limit", num("maximum entries (default 50)")},
            {"source_view_internal",
             {{"type", "boolean"},
              {"description",
               "also list the source view's own internal errors (not the "
               "design's)"}}},
            {"revision", kRevision}}),
       [](DesignSession& s, const json& a) { return s.diagnostics(a); }});
  t.push_back(
      {"files",
       "The design's files: language, library, build order, size, content "
       "hash.",
       obj({{"revision", kRevision}}),
       [](DesignSession& s, const json& a) { return s.files(a); }});
  const json editItem = {
      {"type", "object"},
      {"properties",
       {{"file", str("file name or path (a design file)")},
        {"start", num("first byte to replace")},
        {"end", num("byte after the last one replaced ([start, end))")},
        {"line", num("instead of start: 1-based line")},
        {"col", num("1-based column (bytes)")},
        {"end_line", num("instead of end: line")},
        {"end_col", num("instead of end: column (exclusive)")},
        {"text", str("the replacement")},
        {"expected_hash",
         str("the file's content_hash (from source / files / an earlier "
             "apply_edit): a stale file is refused")}}},
      {"required", {"file", "text", "expected_hash"}}};
  const json edits = {{"type", "array"},
                      {"items", editItem},
                      {"description", "byte-range replacements"}};
  t.push_back(
      {"preview_edit",
       "Check a set of edits without applying them: conflicts (stale hash, "
       "overlap, range), a unified diff per file, and each edit's impact: "
       "the constructs around it, the definition and every instance of it, "
       "the instances an instantiation text writes (generate siblings), "
       "preprocessor regions, includers and dependent units.",
       obj({{"edits", edits}, {"revision", kRevision}}, {"edits"}),
       [](DesignSession& s, const json& a) { return s.previewEdit(a); }});
  t.push_back(
      {"apply_edit",
       "Apply a set of edits atomically (all or none; a stale hash or "
       "overlapping ranges reject the whole set). Edits are held in memory "
       "and compiled by recompile; write: true also writes the files.",
       obj({{"edits", edits},
            {"write",
             {{"type", "boolean"},
              {"description", "also write the edited files"}}},
            {"revision", kRevision}},
           {"edits"}),
       [](DesignSession& s, const json& a) { return s.applyEdit(a); }});
  t.push_back(
      {"recompile",
       "Compile the edited design: a new revision, its diagnostics, and "
       "what changed against the previous one (instances added / removed, "
       "definition, parameter, port width and binding changes), with "
       "timings. Handles from the previous revision become stale.",
       obj({{"measure_cold",
             {{"type", "boolean"},
              {"description",
               "also time a fresh surelog process on the same sources"}}},
            {"revision", kRevision}}),
       [](DesignSession& s, const json& a) { return s.recompile(a); }});
  return t;
}

class Server {
 public:
  explicit Server(FILE* out) : m_out(out), m_tools(tools()) {}

  void run() {
    std::string line;
    while (std::getline(std::cin, line)) {
      if (line.empty() || line == "\r") continue;
      json msg;
      try {
        msg = json::parse(line);
      } catch (const std::exception& e) {
        send(error(nullptr, -32700, std::string("parse error: ") + e.what()));
        continue;
      }
      if (msg.is_array()) {
        json replies = json::array();
        for (const json& m : msg) {
          json r = handle(m);
          if (!r.is_null()) replies.push_back(std::move(r));
        }
        if (!replies.empty()) send(replies);
      } else {
        json r = handle(msg);
        if (!r.is_null()) send(r);
      }
    }
  }

 private:
  void send(const json& j) {
    const std::string s =
        j.dump(-1, ' ', false, json::error_handler_t::replace) + "\n";
    std::fwrite(s.data(), 1, s.size(), m_out);
    std::fflush(m_out);
  }

  static json error(const json& id, int code, const std::string& message) {
    return {{"jsonrpc", "2.0"},
            {"id", id},
            {"error", {{"code", code}, {"message", message}}}};
  }

  static json result(const json& id, json r) {
    return {{"jsonrpc", "2.0"}, {"id", id}, {"result", std::move(r)}};
  }

  json handle(const json& msg) {
    if (!msg.is_object() || !msg.contains("method"))
      return msg.contains("id") ? error(msg["id"], -32600, "invalid request")
                                : json();
    const std::string method = msg["method"].get<std::string>();
    const bool isNotification = !msg.contains("id");
    const json id = isNotification ? json() : msg["id"];
    const json params = msg.value("params", json::object());
    if (method == "initialize") {
      static const char* kVersions[] = {"2025-06-18", "2025-03-26",
                                        "2024-11-05"};
      std::string version = kVersions[0];
      const std::string asked = params.value("protocolVersion", "");
      for (const char* v : kVersions)
        if (asked == v) version = v;
      return result(
          id,
          {{"protocolVersion", version},
           {"capabilities", {{"tools", {{"listChanged", false}}}}},
           {"serverInfo", {{"name", kServerName}, {"version", kServerVersion}}},
           {"instructions",
            "Call load_design first with a Surelog command line. Paths "
            "are hierarchical instance paths without the library "
            "(top.u_fast); spans are {file, line, col, end_line, "
            "end_col, start, end} with byte offsets [start, end). Every "
            "result carries the design revision."}});
    }
    if (isNotification) return json();  // notifications/initialized & co.
    if (method == "ping") return result(id, json::object());
    if (method == "tools/list") {
      json list = json::array();
      for (const Tool& t : m_tools)
        list.push_back({{"name", t.name},
                        {"description", t.description},
                        {"inputSchema", t.schema}});
      return result(id, {{"tools", std::move(list)}});
    }
    if (method == "tools/call") {
      const std::string name = params.value("name", "");
      const json args = params.value("arguments", json::object());
      for (const Tool& t : m_tools) {
        if (name != t.name) continue;
        try {
          json r = t.run(m_session, args);
          return result(id,
                        {{"content",
                          {{{"type", "text"},
                            {"text", r.dump(-1, ' ', false,
                                            json::error_handler_t::replace)}}}},
                         {"isError", false}});
        } catch (const ToolError& e) {
          return result(id,
                        {{"content", {{{"type", "text"}, {"text", e.message}}}},
                         {"isError", true}});
        } catch (const std::exception& e) {
          return result(
              id, {{"content",
                    {{{"type", "text"},
                      {"text", std::string("internal error: ") + e.what()}}}},
                   {"isError", true}});
        }
      }
      return error(id, -32602, "unknown tool '" + name + "'");
    }
    return error(id, -32601, "method not found: " + method);
  }

  FILE* m_out;
  std::vector<Tool> m_tools;
  DesignSession m_session;
};

}  // namespace
}  // namespace SURELOG::mcp

int main(int argc, const char** argv) {
  for (int i = 1; i < argc; ++i) {
    const std::string a = argv[i];
    if (a == "--help" || a == "-h") {
      std::cout << "surelog-mcp: a Model Context Protocol server (stdio) for "
                   "Surelog designs.\nRegister it with: claude mcp add surelog "
                   "-- "
                << argv[0] << "\nSee docs/mcp.md.\n";
      return 0;
    }
    if (a == "--version") {
      std::cout << SURELOG::mcp::kServerVersion << "\n";
      return 0;
    }
  }
  // The protocol owns stdout: keep a handle on it, and send everything else
  // the compiler prints there to stderr.
  const int protocolFd = dup(1);
  dup2(2, 1);
  FILE* out = fdopen(protocolFd, "w");
  if (out == nullptr) return 1;
  SURELOG::Waiver::initWaivers();
  SURELOG::mcp::Server server(out);
  server.run();
  return 0;
}
