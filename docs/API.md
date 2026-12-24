# Surelog's C++ API

A `make install` puts Surelog's headers under `include/Surelog`. This page
says which of them programs built on Surelog can rely on (#3568).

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

## Deprecated

Every other installed header (`Testbench/*`, most of `Design/*`,
`Expression/*`, `Package/Package.h`, `DesignCompile/CompileHelper.h`,
`ErrorReporting/{LogListener,Report,Waiver}.h`, `API/SLAPI.h`, the parse
tree listeners) is not part of the API. None of the programs built on
Surelog that we know of includes one. Each is installed for one more
release with a `#warning` saying so, then is no longer installed. Define
`SURELOG_NO_DEPRECATED_HEADER_WARNING` to silence the warning in the
meantime. If your program needs one, open an issue that says what for.

`Surelog/surelog.h` includes most of the headers above. It warns when it
is included (define `SURELOG_NO_SURELOG_H_WARNING` to silence it): include
the headers you use instead.
