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

/*
 * File:   Precompiled.cpp
 * Author: alain
 *
 * Created on April 28, 2018, 10:27 AM
 */

#include "Surelog/Package/Precompiled.h"

#include <mutex>
#include <string>

#include "Surelog/Common/FileSystem.h"
#include "Surelog/Common/PathId.h"
#include "Surelog/SourceCompile/SymbolTable.h"

namespace SURELOG {
Precompiled* Precompiled::getSingleton() {
  static Precompiled* const singleton = new Precompiled();
  return singleton;
}

Precompiled::Precompiled() {
  addPrecompiled("uvm_pkg", "uvm_pkg.sv");
  addPrecompiled("ovm_pkg", "ovm_pkg.sv");
}

void Precompiled::addPrecompiled(std::string_view packageName,
                                 std::string_view fileName) {
  m_packageMap.emplace(packageName, fileName);
  m_packageFileSet.emplace(fileName);
}

std::string Precompiled::getFileName(std::string_view packageName) const {
  auto found = m_packageMap.find(packageName);
  return (found == m_packageMap.end()) ? "" : found->second;
}

bool Precompiled::isFilePrecompiled(std::string_view fileName) const {
  if (m_packageFileSet.find(fileName) == m_packageFileSet.end()) return false;
  std::lock_guard<std::mutex> guard(m_rejectedMutex);
  return m_rejectedFileSet.find(fileName) == m_rejectedFileSet.end();
}

bool Precompiled::isFilePrecompiled(PathId fileId,
                                    SymbolTable* symbolTable) const {
  std::string_view fileName =
      std::get<1>(FileSystem::getInstance()->getLeaf(fileId, symbolTable));
  return isFilePrecompiled(fileName);
}

void Precompiled::rejectFile(std::string_view fileName) {
  std::lock_guard<std::mutex> guard(m_rejectedMutex);
  m_rejectedFileSet.emplace(fileName);
}

void Precompiled::acceptFile(std::string_view fileName) {
  std::lock_guard<std::mutex> guard(m_rejectedMutex);
  m_acceptedFileSet.emplace(fileName);
}

bool Precompiled::isFileAccepted(std::string_view fileName) const {
  std::lock_guard<std::mutex> guard(m_rejectedMutex);
  return m_acceptedFileSet.find(fileName) != m_acceptedFileSet.end();
}

bool Precompiled::isPackagePrecompiled(std::string_view packageName) const {
  return (m_packageMap.find(packageName) != m_packageMap.end());
}

}  // namespace SURELOG
