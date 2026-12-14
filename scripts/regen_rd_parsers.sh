#!/bin/sh
# Regenerates the recursive-descent parsers from the grammars.
set -e
cd "$(dirname "$0")/.."
python3 scripts/generate_rd_parser.py --grammar grammar/SV3_1aParser.g4 \
  --parser SV3_1aParser --class SvRdParser --start top_level_rule \
  --token-capacity 512 \
  --out-cpp src/SourceCompile/RdParser/SvRdParser.cpp \
  --out-h src/SourceCompile/RdParser/SvRdParser.h --header-include SvRdParser.h
python3 scripts/generate_rd_parser.py --grammar grammar/VhdlParser.g4 \
  --parser VhdlParser --class VhdlRdParser --start design_file \
  --token-capacity 256 \
  --out-cpp src/SourceCompile/RdParser/VhdlRdParser.cpp \
  --out-h src/SourceCompile/RdParser/VhdlRdParser.h --header-include VhdlRdParser.h
