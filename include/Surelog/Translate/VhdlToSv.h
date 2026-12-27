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
 * File:   VhdlToSv.h
 *
 * The SystemVerilog text of the VHDL design units of a file, from their
 * UHDM definitions (built with VhdlUhdmBuilder::setTranslate: generics
 * symbolic, generic maps kept).  What it cannot write with the VHDL
 * meaning is a Refusal: the object and the construct, never a guess.
 */

#ifndef SURELOG_VHDLTOSV_H
#define SURELOG_VHDLTOSV_H
#pragma once

#include <filesystem>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace UHDM {
class BaseClass;
class design;
}  // namespace UHDM

namespace SURELOG {

class VhdlToSv final {
 public:
  struct Refusal {
    const UHDM::BaseClass* at = nullptr;
    std::string what;
  };

  explicit VhdlToSv(const UHDM::design* d);
  ~VhdlToSv();
  VhdlToSv(const VhdlToSv&) = delete;
  VhdlToSv& operator=(const VhdlToSv&) = delete;

  // The design units (packages, entity + architecture pairs) whose
  // declaration is in `file` (canonical path), in source order.
  std::vector<const UHDM::BaseClass*> unitsOf(
      const std::filesystem::path& file) const;

  // The SystemVerilog text of one unit.  Throws a Refusal.
  std::string translate(const UHDM::BaseClass* unit);

 private:
  class Impl;
  std::unique_ptr<Impl> m_impl;
};

}  // namespace SURELOG

#endif /* SURELOG_VHDLTOSV_H */
