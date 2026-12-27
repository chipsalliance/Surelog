# Changelog

Changes that affect programs built on Surelog. The release notes on GitHub
list the rest.

## Unreleased

### Added

- `-vhd2sv -o <dir>` writes a mixed-language design as SystemVerilog (#4909):
  the SystemVerilog sources copied, the VHDL ones translated from the folded
  UHDM model, the source tree mirrored, and `translated.f`.  A construct it
  cannot translate exactly is an error, UH0771, at its position.
  `-sv2vhd` is reserved for the other direction and reports that it is not
  supported yet.  See docs/translate.md.
- `-driversloads` fills the `vpiDriver` / `vpiLoad` relations of the nets and
  variables of the UHDM model (UHDM's `DriversLoads` pass,
  chipsalliance/UHDM#1101): `vpi_iterate(vpiDriver, net)` returns the
  continuous assignments, ports, primitive terminals and procedural
  statements that write the net, `vpiLoad` those that read it.  Without the
  option the model is unchanged.

### Removed

- A `make install` (`cmake --install`) installs only Surelog's API headers
  (#3568): the 33 of `include/` and the 3 generated ones listed in
  `cmake/SurelogApiHeaders.cmake`, plus `Surelog/surelog.h`. The 39 others
  it installed through v2.3 (`Testbench/*`, most of `Design/*`,
  `Expression/*`, `Package/Package.h`, `DesignCompile/CompileHelper.h`,
  `ErrorReporting/{LogListener,Report,Waiver}.h`, `API/SLAPI.h`,
  `SourceCompile/ParseTreeListener.h`, `SourceCompile/ParseTreeTraceListener.h`)
  are internal and no longer installed. The `SURELOG_NO_DEPRECATED_HEADER_WARNING`
  macro, which silenced the warning they carried after v2.3, is gone with them.
  Migration: include the API headers of `docs/API.md`. A program that needs
  an internal header builds against Surelog's source tree, or asks for the
  header to join the API in an issue.

### Changed

- VHDL: a comparison of an `UNSIGNED` with a `SIGNED` or an `INTEGER`
  (`std_logic_arith`, `std_logic_unsigned`) compares the values (#4915). The
  model widens the unsigned operand by a zero bit and makes it signed, so a
  reader applying SystemVerilog rules gets the VHDL result. Before, the
  relation compared both operands as unsigned.

- `Surelog/surelog.h` includes only the API headers (no longer the internal
  ones), and still warns that it is included
  (`SURELOG_NO_SURELOG_H_WARNING` silences it): include the headers you use.
