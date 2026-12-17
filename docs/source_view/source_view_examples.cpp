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

// The use models of docs/source_view.md, as one program.  It reads a .uhdm
// written by `surelog -sourceview` through the UHDM API alone (no Surelog
// library); docs/source_view.md shows how to build it.
//
//   source_view_examples FILE.uhdm list
//   source_view_examples FILE.uhdm write DIR
//   source_view_examples FILE.uhdm span NAME
//   source_view_examples FILE.uhdm refs NAME
//   source_view_examples FILE.uhdm rename NAME NEW DIR
//   source_view_examples FILE.uhdm pp
//   source_view_examples FILE.uhdm vhdl

#include <uhdm/uhdm.h>
#include <uhdm/uhdm_vpi_user.h>
#include <uhdm/vpi_uhdm.h>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace fs = std::filesystem;
using namespace UHDM;  // NOLINT

// [open]
// Restores a .uhdm and returns its source view (nullptr: none).
const source_view* openView(Serializer& serializer, const std::string& path) {
  for (vpiHandle h : serializer.Restore(path)) {
    const design* d = static_cast<const design*>(
        reinterpret_cast<const uhdm_handle*>(h)->object);
    if (d->Source_view() != nullptr) return d->Source_view();
  }
  return nullptr;
}
// [open]

// [model1]
// 1. Lists the files and writes each back, byte for byte, under `dir`.
void listFiles(const source_view* v) {
  for (const source_file* f : *v->Source_files())
    std::cout << f->VpiFileOrder() << " " << f->VpiName() << " ("
              << f->VpiPhysicalPath() << ") language " << f->VpiLanguage()
              << " encoding " << f->VpiEncoding() << " " << f->VpiContentHash()
              << " " << f->VpiSourceContent().size() << " bytes"
              << (f->VpiSynthetic() ? " synthetic" : "") << "\n";
}

void writeFiles(const source_view* v, const fs::path& dir) {
  for (const source_file* f : *v->Source_files()) {
    // vpiPhysicalPath is absolute: re-root it under `dir`.
    const fs::path p = dir / fs::path(f->VpiPhysicalPath()).relative_path();
    fs::create_directories(p.parent_path());
    const std::string_view bytes = f->VpiSourceContent();  // a blob
    std::ofstream(p, std::ios::binary)
        .write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
  }
}
// [model1]

// [model2]
// 2. The source text of a design object: its links, the exact ones first.
std::string_view textOf(const source_node* n) {
  return n->Source_file()->VpiSourceContent().substr(
      n->VpiStartOffset(), n->VpiEndOffset() - n->VpiStartOffset());
}

void printSpans(const source_view* v, std::string_view name) {
  for (const source_link* l : *v->Source_links()) {
    const any* o = l->Linked_object();
    if (o->VpiName() != name) continue;
    const source_node* n = l->Source_node();
    std::cout << UhdmName(o->UhdmType()) << " " << name << ": "
              << n->Source_file()->VpiName() << " [" << n->VpiStartOffset()
              << "," << n->VpiEndOffset() << ") origin " << l->VpiOriginKind()
              << " role " << l->VpiLinkRole() << " instance '"
              << l->VpiInstancePath() << "': \"" << textOf(n) << "\"\n";
  }
}
// [model2]

// [model3]
// 3. Every span that spells a declaration: its name node, and the
// reference node of every object whose actual it is.
const any* referent(const any* o) {
  if (const auto* r = any_cast<const ref_obj*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const bit_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const part_select*>(o)) return r->Actual_group();
  if (const auto* r = any_cast<const indexed_part_select*>(o))
    return r->Actual_group();
  if (const auto* r = any_cast<const func_call*>(o)) return r->Function();
  if (const auto* r = any_cast<const task_call*>(o)) return r->Task();
  return nullptr;
}

struct Span {
  const source_file* file;
  uint32_t start;
  uint32_t end;
};

// Where a declaration spells `name`: its name node; or, for a declaration
// a macro builds (origin Macro: the node is the call `REG(stage)`), the
// name in the call's text, if it is written there once.
bool declarationSpan(const source_link* l, std::string_view name, Span& s) {
  const source_node* n = l->Source_node();
  if (n->VpiSourceKind() == vpiSrcName) {
    s = {n->Source_file(), n->VpiStartOffset(), n->VpiEndOffset()};
    return true;
  }
  if (l->VpiOriginKind() != vpiOriginMacro) return false;
  const std::string_view text = textOf(n);
  auto isId = [](char c) { return std::isalnum((unsigned char)c) || c == '_'; };
  size_t found = std::string_view::npos;
  for (size_t p = text.find(name); p != std::string_view::npos;
       p = text.find(name, p + 1)) {
    if ((p > 0 && isId(text[p - 1])) ||
        (p + name.size() < text.size() && isId(text[p + name.size()])))
      continue;
    if (found != std::string_view::npos) return false;  // ambiguous
    found = p;
  }
  if (found == std::string_view::npos) return false;  // in the macro body
  const uint32_t start = n->VpiStartOffset() + static_cast<uint32_t>(found);
  s = {n->Source_file(), start, start + static_cast<uint32_t>(name.size())};
  return true;
}

std::vector<Span> renameSpans(const source_view* v, std::string_view name) {
  // The declarations: the objects of that name that refer to nothing.
  std::set<const any*> decls;
  for (const source_link* l : *v->Source_links())
    if (l->Linked_object()->VpiName() == name &&
        referent(l->Linked_object()) == nullptr)
      decls.insert(l->Linked_object());
  // Where they are spelled, and the references to them; one per span.
  std::vector<Span> spans;
  std::set<std::pair<const source_file*, uint32_t>> seen;
  for (const source_link* l : *v->Source_links()) {
    const source_node* n = l->Source_node();
    Span s;
    if (decls.count(l->Linked_object()) != 0) {
      if (!declarationSpan(l, name, s)) continue;
    } else if (decls.count(referent(l->Linked_object())) != 0 &&
               n->VpiSourceKind() == vpiSrcReference) {
      s = {n->Source_file(), n->VpiStartOffset(), n->VpiEndOffset()};
    } else {
      continue;
    }
    if (seen.emplace(s.file, s.start).second) spans.push_back(s);
  }
  return spans;
}
// [model3]

// [model4]
// 4. Renames: replaces every span, last first so the earlier offsets stay
// valid, and writes the edited files under `dir`.  Any byte outside the
// spans -- comments, white space, line endings, encoding -- is kept.
void rename(const source_view* v, std::string_view name, const std::string& to,
            const fs::path& dir) {
  std::map<const source_file*, std::vector<Span>> byFile;
  for (const Span& s : renameSpans(v, name)) byFile[s.file].push_back(s);
  writeFiles(v, dir);  // the untouched files too
  for (auto& [f, spans] : byFile) {
    std::sort(spans.begin(), spans.end(),
              [](const Span& a, const Span& b) { return a.start > b.start; });
    std::string bytes(f->VpiSourceContent());
    for (const Span& s : spans) bytes.replace(s.start, s.end - s.start, to);
    const fs::path p = dir / fs::path(f->VpiPhysicalPath()).relative_path();
    std::ofstream(p, std::ios::binary)
        .write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
    std::cout << p.string() << ": " << spans.size() << " spans\n";
  }
}
// [model4]

// [model5]
// 5. The preprocessor's records: conditional arms (which one was read, and
// under what predicate), inactive text, macro definitions and expansions,
// includes.
void printPreprocessor(const source_view* v) {
  for (const source_file* f : *v->Source_files()) {
    if (f->Source_regions() != nullptr)
      for (const source_region* r : *f->Source_regions())
        std::cout << f->VpiName() << " region " << r->VpiSourceKind() << " '"
                  << r->VpiName() << "' [" << r->VpiStartOffset() << ","
                  << r->VpiEndOffset() << ") group " << r->VpiRegionGroup()
                  << " selected " << r->VpiSelected() << " predicate '"
                  << r->VpiPredicate() << "'\n";
    if (f->Source_occurrences() != nullptr)
      for (const source_occurrence* o : *f->Source_occurrences()) {
        std::cout << f->VpiName() << " occurrence " << o->VpiSourceKind()
                  << " '" << o->VpiName() << "' [" << o->VpiStartOffset() << ","
                  << o->VpiEndOffset() << ")";
        if (o->Target_file() != nullptr)  // an include
          std::cout << " includes " << o->Target_file()->VpiName();
        if (const source_region* d = o->Definition())  // a macro expansion
          std::cout << " defined in " << d->Source_file()->VpiName() << " ["
                    << d->VpiStartOffset() << "," << d->VpiEndOffset() << ")";
        std::cout << "\n";
      }
  }
}
// [model5]

// [model6]
// 6. VHDL: a design object's name is lowercase, its name node is spelled as
// written.
void printVhdlNames(const source_view* v) {
  for (const source_link* l : *v->Source_links()) {
    const source_node* n = l->Source_node();
    if (n->Source_file()->VpiLanguage() != vpiVhdlLanguage ||
        n->VpiSourceKind() != vpiSrcName ||
        l->VpiOriginKind() != vpiOriginExact)
      continue;
    std::cout << UhdmName(l->Linked_object()->UhdmType()) << " '"
              << l->Linked_object()->VpiName() << "' is written '" << textOf(n)
              << "' in " << n->Source_file()->VpiName() << " ("
              << n->Source_file()->VhpiLibLogicalNameP() << ")\n";
  }
}
// [model6]

int main(int argc, char** argv) {
  if (argc < 3) {
    std::cerr << "usage: source_view_examples FILE.uhdm "
                 "list|write DIR|span NAME|refs NAME|rename NAME NEW DIR|pp|"
                 "vhdl\n";
    return 2;
  }
  Serializer serializer;
  const source_view* v = openView(serializer, argv[1]);
  if (v == nullptr || v->Source_files() == nullptr) {
    std::cerr << argv[1] << ": no source view (compile with -sourceview)\n";
    return 1;
  }
  const std::string cmd = argv[2];
  if (cmd == "list") {
    listFiles(v);
  } else if (cmd == "write" && argc == 4) {
    writeFiles(v, argv[3]);
  } else if (cmd == "span" && argc == 4) {
    printSpans(v, argv[3]);
  } else if (cmd == "refs" && argc == 4) {
    for (const Span& s : renameSpans(v, argv[3]))
      std::cout << s.file->VpiName() << " [" << s.start << "," << s.end
                << ")\n";
  } else if (cmd == "rename" && argc == 6) {
    rename(v, argv[3], argv[4], argv[5]);
  } else if (cmd == "pp") {
    printPreprocessor(v);
  } else if (cmd == "vhdl") {
    printVhdlNames(v);
  } else {
    std::cerr << "unknown command\n";
    return 2;
  }
  return 0;
}
