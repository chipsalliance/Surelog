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
 * File:   SvToVhdl.h
 *
 * The VHDL text of the SystemVerilog modules of a file, from their UHDM
 * definitions (parameters symbolic).  What it cannot write with the
 * SystemVerilog meaning is a Refusal: the object and the construct, never
 * a guess.
 */

#ifndef SURELOG_SVTOVHDL_H
#define SURELOG_SVTOVHDL_H
#pragma once

#include <filesystem>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace UHDM {
class BaseClass;
class design;
}  // namespace UHDM

namespace SURELOG {

class SvToVhdl final {
 public:
  struct Refusal {
    const UHDM::BaseClass* at = nullptr;
    std::string what;
  };

  // What a translation leaves out, where it was (a concurrent assertion).
  struct Note {
    const UHDM::BaseClass* at = nullptr;
    std::string what;
  };

  explicit SvToVhdl(const UHDM::design* d);
  ~SvToVhdl();
  SvToVhdl(const SvToVhdl&) = delete;
  SvToVhdl& operator=(const SvToVhdl&) = delete;

  // The SystemVerilog units whose declaration is in `file` (canonical
  // path): its packages, its functions outside any module (one unit), then
  // its modules, in source order.
  std::vector<const UHDM::BaseClass*> unitsOf(
      const std::filesystem::path& file) const;

  // The VHDL text of one unit: an entity and its architecture, or a
  // package.  Throws a Refusal.
  std::string translate(const UHDM::BaseClass* unit);

  // The notes of the last translate().
  const std::vector<Note>& notes() const;

  // Of each file translated, the files it must be analysed after: of the
  // modules it instantiates, and of the functions outside any module (of
  // `$unit`) it calls.
  const std::map<std::filesystem::path, std::set<std::filesystem::path>>&
  unitUses() const;

  // The package of the functions the translations call (sv2vhd_pkg.vhd).
  static std::string supportPackage();

 private:
  class Impl;
  std::unique_ptr<Impl> m_impl;
};

}  // namespace SURELOG

#endif /* SURELOG_SVTOVHDL_H */
