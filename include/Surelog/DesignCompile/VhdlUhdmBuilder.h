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
 * File:   VhdlUhdmBuilder.h
 *
 * Builds the UHDM model of the VHDL design units Surelog parsed
 * (VhdlParseFile), following the mapping of UHDM's docs/vhdl.md: a VHDL
 * construct whose meaning matches an existing UHDM class IS that class.
 *
 *   entity + architecture  -> module_inst (AllModules: the definition,
 *                             TopModules: the elaborated instance tree)
 *   generic / constant     -> parameter + param_assign
 *   port / signal          -> port + net
 *   process                -> always (process_stmt)
 *   concurrent assignment  -> cont_assign
 *   for / if generate      -> gen_scope_array (unrolled per instance)
 *   package                -> package
 *   subprogram             -> function / task
 *
 * The definition of an entity is its architecture elaborated with the
 * generic defaults; an elaborated instance is elaborated with its actual
 * generics, so widths, loop bounds and if-generates are folded per instance.
 */

#ifndef SURELOG_VHDLUHDMBUILDER_H
#define SURELOG_VHDLUHDMBUILDER_H
#pragma once

#include <string>
#include <vector>

namespace UHDM {
class Serializer;
class design;
}  // namespace UHDM

namespace SURELOG {

class ErrorContainer;
class SymbolTable;
class VhdlParseFile;

class VhdlUhdmBuilder final {
 public:
  VhdlUhdmBuilder(UHDM::Serializer& serializer, SymbolTable* symbols,
                  ErrorContainer* errors);
  ~VhdlUhdmBuilder();

  // Adds the VHDL design units of `files` to `d`: packages to AllPackages,
  // entity definitions to AllModules and the elaborated hierarchy of every
  // top entity (one not instantiated by any other, or one named in
  // `requestedTops`) to TopModules.  Returns the name of the first top.
  std::string build(UHDM::design* d, const std::vector<VhdlParseFile*>& files,
                    const std::vector<std::string>& requestedTops);

 private:
  class Impl;
  Impl* m_impl;
};

}  // namespace SURELOG

#endif /* SURELOG_VHDLUHDMBUILDER_H */
