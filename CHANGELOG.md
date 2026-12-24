# Changelog

Changes that affect programs built on Surelog. The release notes on GitHub
list the rest.

## Unreleased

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

- `Surelog/surelog.h` includes only the API headers (no longer the internal
  ones), and still warns that it is included
  (`SURELOG_NO_SURELOG_H_WARNING` silences it): include the headers you use.
