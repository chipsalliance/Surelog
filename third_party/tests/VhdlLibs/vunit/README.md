# VUnit

VUnit's VHDL library (library `vunit_lib`), from `vunit/vhdl`.

- Source: https://github.com/VUnit/vunit
- Tag: v4.7.1 (commit a630c4404cd136989ce33e3691d4fbf2c20fc5d8)
- License: MPL-2.0 (see LICENSE.rst). The files are unmodified copies, at
  their path below `vunit/vhdl`; the libraries VUnit redistributes
  (OSVVM, JSON-for-VHDL) are not kept.

Kept: the files `vunit/builtins.py` adds for VHDL-2008 (by the `93`,
`2002p`, `2008m`, `2019p` markers in their names), restricted to the
transitive closure of `vunit_context` (55 files, all in `vunit.map`).

Not kept yet: `com_context` (gna/issue43's test_tb) and `vc_context`
(gna/issue2448's VUnit testbenches).  VUnit's `com/src/com_types.vhd`
makes Surelog run out of memory (over 6 GB, its package body's push / pop
overloads on msg_t; reproduced with com_types.vhd alone in vunit_lib), so
the entries that need them would crash the regression.  Add com/src and the
verification components' packages once that is fixed.

Used by VhdlCompliance and by GhdlGna gna/issue43, issue293, issue295,
issue816, issue1914, issue2448, issue2654, issue2691, issue2727.
