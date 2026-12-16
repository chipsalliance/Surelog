#!/bin/bash
# Milestone-1 inventory: run surelog on each source-aware fixture and list
# every UHDM object with its file and line:col-endline:endcol.
#   run_inventory.sh <surelog-build-dir> <out-dir>
# The build dir must hold bin/surelog and the UHDM static libraries.
set -e
B=$(realpath "$1"); OUT=$(realpath -m "$2"); HERE=$(cd "$(dirname "$0")/.." && pwd)
U=$B/third_party/UHDM; S=$HERE/../../third_party/UHDM
mkdir -p "$OUT"
g++ -std=c++20 -O1 -I"$U/generated" -I"$U/generated/src" \
  -I"$S/third_party/capnproto/c++/src" "$HERE/tools/uhdm_locs.cpp" -o "$OUT/uhdm_locs" \
  "$U/lib/libuhdm.a" "$U/third_party/capnproto/c++/src/capnp/libcapnp.a" \
  "$U/third_party/capnproto/c++/src/kj/libkj.a" -lpthread
for t in Sv Vhdl MxSvTop MxVhdlTop; do
  mkdir -p "$OUT/$t"
  (cd "$HERE/$t" && "$B/bin/surelog" $(cat cmd.args) -o "$OUT/$t/out" > "$OUT/$t/log.txt" 2>&1)
  "$OUT/uhdm_locs" "$OUT/$t/out/slpp_all/surelog.uhdm" > "$OUT/$t/locs.txt"
  echo "$t: $(grep -c . "$OUT/$t/locs.txt") objects"
done
