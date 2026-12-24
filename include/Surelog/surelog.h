/*
 Copyright 2019 Alain Dargelas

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

#ifndef SURELOG_PUBLIC_SURELOG_H
#define SURELOG_PUBLIC_SURELOG_H
#pragma once

// Header file for Surelog library
//
// This header includes all of Surelog's API (docs/API.md, #3568); prefer to
// include only the headers you use.  What programs built on Surelog
// include today:
//
//  - to run Surelog and get its UHDM design (uhdm2rtlil, synlig, ...):
//      Surelog/API/Surelog.h            start_compiler, get_uhdm_design,
//                                       shutdown_compiler
//      Surelog/CommandLine/CommandLineParser.h
//      Surelog/ErrorReporting/ErrorContainer.h
//      Surelog/SourceCompile/SymbolTable.h
//  - for the errors it reports:
//      Surelog/ErrorReporting/{Error,ErrorDefinition,Location}.h
//      Surelog/Common/{PathId,SymbolId}.h
//  - for its file system (paths of the sources):
//      Surelog/Common/{FileSystem,PlatformFileSystem}.h
//  - for its own design model and parse tree (less stable):
//      Surelog/Design/{Design,ModuleInstance,ModuleDefinition,
//                      FileContent}.h
//      Surelog/Common/NodeId.h, Surelog/SourceCompile/VObjectTypes.h
//      Surelog/Library/{Library,LibrarySet}.h
//      Surelog/Config/{Config,ConfigSet}.h
//  - for the Python API: Surelog/API/PythonAPI.h
//
// Including this header warns; define SURELOG_NO_SURELOG_H_WARNING to
// silence it.

#if !defined(SURELOG_NO_SURELOG_H_WARNING)
#if defined(_MSC_VER)
#pragma message( \
    "Surelog/surelog.h includes all of Surelog's API: include the headers you use (listed in it, docs/API.md)")
#else
#warning \
    "Surelog/surelog.h includes all of Surelog's API: include the headers you use (listed in it, docs/API.md)"
#endif
#endif

// IWYU pragma: begin_exports

#include <Surelog/API/PythonAPI.h>
#include <Surelog/API/Surelog.h>
#include <Surelog/CommandLine/CommandLineParser.h>
#include <Surelog/Common/ClockingBlockHolder.h>
#include <Surelog/Common/Containers.h>
#include <Surelog/Common/FileSystem.h>
#include <Surelog/Common/NodeId.h>
#include <Surelog/Common/PathId.h>
#include <Surelog/Common/PlatformFileSystem.h>
#include <Surelog/Common/PortNetHolder.h>
#include <Surelog/Common/RTTI.h>
#include <Surelog/Common/SymbolId.h>
#include <Surelog/Config/Config.h>
#include <Surelog/Config/ConfigSet.h>
#include <Surelog/Design/ClockingBlock.h>
#include <Surelog/Design/Design.h>
#include <Surelog/Design/DesignComponent.h>
#include <Surelog/Design/FileCNodeId.h>
#include <Surelog/Design/FileContent.h>
#include <Surelog/Design/LetStmt.h>
#include <Surelog/Design/ModPort.h>
#include <Surelog/Design/ModuleDefinition.h>
#include <Surelog/Design/ModuleInstance.h>
#include <Surelog/Design/Signal.h>
#include <Surelog/Design/VObject.h>
#include <Surelog/Design/ValuedComponentI.h>
#include <Surelog/ErrorReporting/Error.h>
#include <Surelog/ErrorReporting/ErrorContainer.h>
#include <Surelog/ErrorReporting/ErrorDefinition.h>
#include <Surelog/ErrorReporting/Location.h>
#include <Surelog/Library/Library.h>
#include <Surelog/Library/LibrarySet.h>
#include <Surelog/SourceCompile/SymbolTable.h>
#include <Surelog/SourceCompile/VObjectTypes.h>

// IWYU pragma: end_exports

#endif  // SURELOG_PUBLIC_SURELOG_H
