#!/bin/bash
# Byte-exact round trips of the source view (-sourceview) on every fixture:
# compiles it, then uhdm-source-emit --check reads the files back from the
# .uhdm alone and compares them with the sources, checks the nesting of the
# nodes, the name nodes and that the text no record covers is whitespace and
# comments.  --list output goes to <out>/<fixture>/list.txt.
#   run_roundtrip.sh <surelog build dir> <out dir>
set -u
build=$(cd "$1" && pwd)
out=$(mkdir -p "$2" && cd "$2" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
status=0
for dir in "$here"/*/; do
  name=$(basename "$dir")
  [ -f "$dir/cmd.args" ] || continue
  rm -rf "$out/$name"
  (cd "$dir" && "$build/bin/surelog" -sourceview -o "$out/$name" \
       $(cat cmd.args) > "$out/$name.log" 2>&1)
  if ! "$build/third_party/UHDM/bin/uhdm-source-emit" --check --stats --list \
       "$out/$name/slpp_all/surelog.uhdm" > "$out/$name/list.txt"; then
    echo "FAIL $name"
    status=1
  else
    echo "PASS $name: $(grep '^files' "$out/$name/list.txt")"
  fi
done
exit $status
