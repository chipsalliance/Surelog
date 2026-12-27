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
 * File:   Translator.h
 *
 * -vhd2sv / -sv2vhd: writes a mixed SystemVerilog / VHDL design in one
 * language under the output directory.  A source already in the target
 * language is copied as it is; a source in the other language is
 * translated from the UHDM model of its design units (the definitions,
 * AllModules / AllPackages, not the elaborated tree), one output file per
 * input file at the same path relative to the sources' common directory.
 * See docs/translate.md.
 */

#ifndef SURELOG_TRANSLATOR_H
#define SURELOG_TRANSLATOR_H
#pragma once

#include <uhdm/vpi_user.h>

namespace SURELOG {

class CommandLineParser;
class ErrorContainer;
class SymbolTable;

// Writes the translation of `design` (the vpiHandle of the UHDM design, read
// only) as
// `clp` asks (translateTarget()).  Reports what it refuses or cannot write;
// false when a file was not written.
bool translateDesign(CommandLineParser* clp, ErrorContainer* errors,
                     SymbolTable* symbols, const PLI_UINT32* design);

}  // namespace SURELOG

#endif /* SURELOG_TRANSLATOR_H */
