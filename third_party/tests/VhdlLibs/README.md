# VhdlLibs

Copies of the VHDL libraries that cases of the imported VHDL test suites
use and that the suites do not ship (the upstream test scripts build them
from elsewhere, or the bug reports came without them).  Not a test: no
`.sl` file.  `tests/create_vhdl_batch.py` gives a batch entry the map of a
library whose units the entry names and its own test does not declare;
the map assigns the files to their library (`library osvvm ...;`) and
compiles them.

| directory | library | upstream | license |
|---|---|---|---|
| `osvvm` | `osvvm` | OSVVM utility library, tag 2026.09 | Apache-2.0 |
| `vunit` | `vunit_lib` | VUnit's VHDL library, tag v4.7.1 | MPL-2.0 |
| `nvc` | `nvc` | nvc's `lib/nvc` packages, commit 98867437 | Apache-2.0 |

Only the VHDL sources the suites need are kept, with their transitive
dependencies, as the upstream build selects them for VHDL-2008; each
directory's README says which.

The paths in a map are written so that the library-map lexer reads them: a
SystemVerilog keyword, a number or a `-` in a file name is spelled `?`,
which matches one character (`?rotected.v08.vhdl`, `codec?????p.vhd`).
