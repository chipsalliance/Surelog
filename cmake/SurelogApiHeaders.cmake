# The headers `make install` ships, and only those (#3568): the API of
# docs/API.md, closed over their includes.  Declared here and nowhere else:
# CMakeLists.txt installs them, and tests/TestInstall compiles each of them
# on its own against an install and fails if the install has any other.
# SURELOG_API_HEADERS are relative to include/, SURELOG_API_GENERATED_HEADERS
# to the generated include/ of the build.
set(SURELOG_API_HEADERS
  Surelog/API/PythonAPI.h
  Surelog/API/Surelog.h
  Surelog/CommandLine/CommandLineParser.h
  Surelog/Common/ClockingBlockHolder.h
  Surelog/Common/Containers.h
  Surelog/Common/FileSystem.h
  Surelog/Common/NodeId.h
  Surelog/Common/PathId.h
  Surelog/Common/PlatformFileSystem.h
  Surelog/Common/PortNetHolder.h
  Surelog/Common/RTTI.h
  Surelog/Common/SymbolId.h
  Surelog/Config/Config.h
  Surelog/Config/ConfigSet.h
  Surelog/Design/ClockingBlock.h
  Surelog/Design/Design.h
  Surelog/Design/DesignComponent.h
  Surelog/Design/FileCNodeId.h
  Surelog/Design/FileContent.h
  Surelog/Design/LetStmt.h
  Surelog/Design/ModPort.h
  Surelog/Design/ModuleDefinition.h
  Surelog/Design/ModuleInstance.h
  Surelog/Design/Signal.h
  Surelog/Design/VObject.h
  Surelog/Design/ValuedComponentI.h
  Surelog/ErrorReporting/Error.h
  Surelog/ErrorReporting/ErrorContainer.h
  Surelog/ErrorReporting/ErrorDefinition.h
  Surelog/ErrorReporting/Location.h
  Surelog/Library/Library.h
  Surelog/Library/LibrarySet.h
  Surelog/SourceCompile/SymbolTable.h
  Surelog/surelog.h
)
set(SURELOG_API_GENERATED_HEADERS
  Surelog/SourceCompile/VObjectTypes.h
  Surelog/config.h
  Surelog/surelog-version.h
)
