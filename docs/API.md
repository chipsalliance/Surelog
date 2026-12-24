# Surelog's C++ API

A `make install` puts Surelog's API headers under `include/Surelog`, and
no other header of Surelog (#3568). This page says what each of them is
for, and how much programs built on Surelog can rely on it. The list is
`cmake/SurelogApiHeaders.cmake`; `tests/TestInstall` compiles each header
on its own against an install, with `-Wall -Wextra -Werror`, and fails if
the install has any other.

## Stable

These headers are kept source compatible across releases. A change that
breaks a program using them comes with a deprecation period.

| Header | For |
|---|---|
| `Surelog/API/Surelog.h` | `start_compiler`, `get_uhdm_design`, `shutdown_compiler`: running Surelog and getting its UHDM design |
| `Surelog/CommandLine/CommandLineParser.h` | the command line Surelog runs with |
| `Surelog/ErrorReporting/ErrorContainer.h` | the errors it reports |
| `Surelog/SourceCompile/SymbolTable.h` | the symbol table the above share |
| `Surelog/ErrorReporting/{Error,ErrorDefinition,Location}.h` | reading those errors |
| `Surelog/Common/{PathId,SymbolId,FileSystem,PlatformFileSystem}.h` | the paths of the sources |
| `Surelog/surelog-version.h`, `Surelog/config.h` | the version and the build configuration |

A program that runs Surelog and reads its UHDM design (uhdm2rtlil, synlig)
needs only the first four, with UHDM's own headers.

## Best effort

These headers are installed, but Surelog's own design model and parse tree
change with its internals. They change only when there is a reason, and
the change is not announced.

- `Surelog/Design/{Design,ModuleInstance,ModuleDefinition,FileContent}.h`
  and what they include: `Design/{ClockingBlock,DesignComponent,FileCNodeId,LetStmt,ModPort,Signal,VObject,ValuedComponentI}.h`,
  `Common/{ClockingBlockHolder,Containers,NodeId,PortNetHolder,RTTI}.h`
- `Surelog/SourceCompile/VObjectTypes.h`, generated from the grammar: its
  values change with it
- `Surelog/Library/{Library,LibrarySet}.h`, `Surelog/Config/{Config,ConfigSet}.h`
- `Surelog/API/PythonAPI.h`

## Not installed

Every other header of Surelog (`Testbench/*`, most of `Design/*`,
`Expression/*`, `Package/Package.h`, `DesignCompile/*`,
`ErrorReporting/{LogListener,Report,Waiver}.h`, `API/SLAPI.h`, the parse
tree listeners, ...) is internal and is no longer installed. None of the
programs built on Surelog that we know of (uhdm2rtlil, synlig,
verihogg-lint, conda-forge's package test) includes one. A program that
needs one builds against Surelog's source tree (`include/` and the
build's generated `include/`), as uhdm2rtlil does with Surelog as a
subdirectory, and is on its own across releases; or open an issue that
says what for, to make it part of the API.

`Surelog/surelog.h` includes all of the headers above. It warns when it
is included (define `SURELOG_NO_SURELOG_H_WARNING` to silence it):
include the headers you use instead.
