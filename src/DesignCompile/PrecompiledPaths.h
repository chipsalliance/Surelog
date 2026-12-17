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

#ifndef SURELOG_PRECOMPILEDPATHS_H
#define SURELOG_PRECOMPILEDPATHS_H
#pragma once

#include <uhdm/uhdm_forward_decl.h>

#include <filesystem>

namespace SURELOG {

// The objects of a precompiled VHDL library (<pkg>/<lib>/<lib>.uhdm) name
// the files it was compiled from, which ship beside it in <pkg>/<lib>/src
// (cmake/PrecompileVhdlLibrary.cmake), by the paths they had in the build
// tree.  Re-roots every file named under `root` on `sourceDir`, the
// directory the library is restored from, when that directory has a file of
// the same name: an installed library then names its installed sources, not
// the build machine's (#4619).
void relocatePrecompiledFiles(const UHDM::any* root,
                              const std::filesystem::path& sourceDir);

}  // namespace SURELOG

#endif  // SURELOG_PRECOMPILEDPATHS_H
