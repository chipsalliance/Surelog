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
 * File:   FoldedModelCheck.h
 *
 * -checkfolded: compares each module definition of the UHDM model
 * (uhdmallModules) with its elaborated instances (uhdmtopModules) and
 * reports what the definition does not hold.
 */

#ifndef SURELOG_FOLDEDMODELCHECK_H
#define SURELOG_FOLDEDMODELCHECK_H
#pragma once

#include <uhdm/uhdm_forward_decl.h>
#include <uhdm/vpi_user.h>

#include <string>
#include <vector>

namespace SURELOG {

class ErrorContainer;
class SymbolTable;

// One thing a module or interface definition does not hold that its
// elaborated instances do.  `kind` is one of foldedCheckKinds(), prefixed
// with "interface " for an interface definition; `at` is the object of the
// definition, or of an instance when the definition has none.
struct FoldedMismatch {
  std::string kind;
  const UHDM::any* at = nullptr;
  std::string what;
};

// The kinds, in report order.
const std::vector<std::string>& foldedCheckKinds();

// The mismatches of the definitions of `d`, once per definition, kind and
// name.
std::vector<FoldedMismatch> checkFoldedModel(const UHDM::design* d);

// -checkfolded: reports each mismatch of the design (the vpiHandle of the
// UHDM design) as a note, then the count of each kind.
void reportFoldedModel(ErrorContainer* errors, SymbolTable* symbols,
                       const PLI_UINT32* design);

}  // namespace SURELOG

#endif /* SURELOG_FOLDEDMODELCHECK_H */
