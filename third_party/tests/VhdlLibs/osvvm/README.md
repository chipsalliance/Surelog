# OSVVM

The OSVVM utility library (library `osvvm`).

- Source: https://github.com/OSVVM/OSVVM
- Tag: 2026.09 (commit 716d751566b4fb6479f69c38cc01790744c911b7)
- License: Apache-2.0 (see LICENSE.md). The files are unmodified copies.

Kept: the files `osvvm.pro` analyzes for a VHDL-2008 simulator with generic
packages (GHDL): the `deprecated/*_c.vhd` 2008 versions of the 2019
packages, `OsvvmScriptSettingsPkg_default.vhd`, `OsvvmSettingsPkg_default.vhd`
and `CoverageVendorApiPkg_default.vhd`; of those, the transitive closure of
the packages the suites name (AlertLogPkg, MemoryGenericPkg, MemoryPkg,
MemorySupportPkg, OsvvmContext, RandomPkg, ResolutionPkg,
ScoreboardGenericPkg, TbUtilPkg): 44 files.  `osvvm.map` lists them.

Used by GhdlGna gna/issue467, issue2166, issue2353, issue2448, issue2691,
issue3014, issue553 (gna/issue317 and issue1980 ship their own OSVVM).
