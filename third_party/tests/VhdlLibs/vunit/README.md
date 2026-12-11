# VUnit

VUnit's VHDL library (library `vunit_lib`), from `vunit/vhdl`.

- Source: https://github.com/VUnit/vunit
- Tag: v4.7.1 (commit a630c4404cd136989ce33e3691d4fbf2c20fc5d8)
- License: MPL-2.0 (see LICENSE.rst). The files are unmodified copies, at
  their path below `vunit/vhdl`; the libraries VUnit redistributes
  (OSVVM, JSON-for-VHDL) are not kept.

Kept: the files `vunit/builtins.py` adds for VHDL-2008 (by the `93`,
`2002p`, `2008m`, `2019p` markers in their names), restricted to the
transitive closure of `vunit_context`, `com_context` and `vc_context`
(88 files, all in `vunit.map`).  The verification components' entities
are not kept: no test instantiates one.

Used by VhdlCompliance and by GhdlGna gna/issue43, issue293, issue295,
issue816, issue1914, issue2448, issue2654, issue2691, issue2727.
