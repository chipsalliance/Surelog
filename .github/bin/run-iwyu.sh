#!/usr/bin/env bash
# Copyright 2026 The Surelog Authors.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Runs include-what-you-use over Surelog's own sources (src/, with the
# headers of include/Surelog) -- never third_party or the generated parser.
#
#   run-iwyu.sh [<base-ref>]
#
# The full report goes to Surelog_iwyu.out and its summary to
# Surelog_iwyu_summary.txt.  With <base-ref> (origin/master in CI), exits 1
# when IWYU would remove an include or a declaration on a line changed since
# <base-ref> (an unused include the change brings, in a source or in a
# header), or when a changed source does not compile under IWYU; without, it
# only reports.  The findings the tree already has are reported, not gated.
#
# Environment: IWYU_TOOL (iwyu_tool, or iwyu_tool.py), IWYU_JOBS (nproc),
# IWYU_EXTRA_ARGS (more clang/IWYU arguments, e.g. -resource-dir <dir>).

set -u

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "${ROOT}" || exit 2

if [ ! -r compile_commands.json ]; then
  echo "To get compile_commands.json, run in root of project and"
  echo "  make run-cmake-release && make -C build surelog"
  echo "  ln -sf build/compile_commands.json ."
  exit 2
fi

IWYU_TOOL=${IWYU_TOOL:-$(command -v iwyu_tool || command -v iwyu_tool.py)}
if [ -z "${IWYU_TOOL}" ]; then
  echo "iwyu_tool not found: install include-what-you-use"
  exit 2
fi
IWYU_JOBS=${IWYU_JOBS:-$(nproc)}
BASE=${1:-}

# Surelog's own translation units, as compile_commands.json lists them.
mapfile -t FILES < <(python3 - "${ROOT}" <<'EOF'
import json, os, sys
root = os.path.realpath(sys.argv[1])
src = os.path.join(root, 'src') + os.sep
with open(os.path.join(root, 'compile_commands.json')) as f:
  entries = json.load(f)
files = set()
for e in entries:
  path = os.path.realpath(os.path.join(e.get('directory', ''), e['file']))
  if path.startswith(src) and not path.endswith('hellouhdm.cpp'):
    files.add(path)
print('\n'.join(sorted(files)))
EOF
)

# The lines the change adds or modifies, and the headers it touches, which
# IWYU checks wherever a translation unit includes them.
CHANGED=""
CHECK_ALSO=()
if [ -n "${BASE}" ]; then
  CHANGED=Surelog_iwyu_changed.txt
  git diff -U0 --diff-filter=d "${BASE}"...HEAD \
      -- 'src/*.cpp' 'src/*.h' 'include/Surelog/*.h' |
    awk '/^\+\+\+ b\// { file = substr($0, 7) }
         /^@@ / { split($3, r, ","); n = (r[2] == "") ? 1 : r[2];
                  if (n > 0) print file, substr(r[1], 2),
                                   substr(r[1], 2) + n - 1 }' > "${CHANGED}"
  while read -r f; do
    CHECK_ALSO+=(-Xiwyu "--check_also=${ROOT}/$f")
  done < <(cut -d' ' -f1 "${CHANGED}" | sort -u | grep '\.h$')
fi

echo "IWYU over ${#FILES[@]} translation units, ${IWYU_JOBS} jobs"
# shellcheck disable=SC2086
"${IWYU_TOOL}" -p . -j "${IWYU_JOBS}" "${FILES[@]}" -- \
  -Xiwyu "--mapping_file=${ROOT}/.iwyu.imp" \
  "${CHECK_ALSO[@]}" ${IWYU_EXTRA_ARGS:-} > Surelog_iwyu.out 2>&1

python3 "${ROOT}/.github/bin/iwyu-summary.py" Surelog_iwyu.out "${ROOT}" \
  ${CHANGED} > Surelog_iwyu_summary.txt
STATUS=$?
sed -n '/^IWYU: /,$p' Surelog_iwyu_summary.txt
exit ${STATUS}
