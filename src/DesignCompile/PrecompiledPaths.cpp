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

#include "PrecompiledPaths.h"

#include <uhdm/UhdmListener.h>
#include <uhdm/uhdm.h>

#include <filesystem>
#include <map>
#include <string>
#include <string_view>
#include <system_error>

namespace SURELOG {

namespace {
class Relocator final : public UHDM::UhdmListener {
 public:
  explicit Relocator(const std::filesystem::path& sourceDir)
      : m_sourceDir(sourceDir) {}

 protected:
  void enterAny(const UHDM::any* const object) final {
    const std::string_view file = object->VpiFile();
    if (file.empty()) return;
    auto it = m_relocated.find(file);
    if (it == m_relocated.end()) {
      std::string to(file);
      const std::filesystem::path candidate =
          m_sourceDir / std::filesystem::path(file).filename();
      std::error_code ec;
      if (std::filesystem::is_regular_file(candidate, ec))
        to = candidate.string();
      it = m_relocated.emplace(std::string(file), std::move(to)).first;
    }
    if (it->second != file) const_cast<UHDM::any*>(object)->VpiFile(it->second);
  }

 private:
  const std::filesystem::path m_sourceDir;
  std::map<std::string, std::string, std::less<>> m_relocated;
};
}  // namespace

void relocatePrecompiledFiles(const UHDM::any* root,
                              const std::filesystem::path& sourceDir) {
  if (root == nullptr) return;
  Relocator relocator(sourceDir);
  relocator.listenAny(root);
}

}  // namespace SURELOG
