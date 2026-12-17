# Rebuilds the precompiled UVM package against the INSTALLED UVM sources.
#
#   install(CODE "set(SURELOG_BINARY <installed surelog>)
#                 set(SURELOG_SHARE <installed share/surelog>)
#                 include(PrecompileInstalledUVM.cmake)")
#
# A precompiled package is used only for the very files it was built from
# (PPCache::precompiledFilesMatch): the cache built in the build tree never
# matches an installed design.  This one is built from
# <share>/1800.2-2020.3.1/src, where the UVM sources are installed, and
# written to <share>/pkg/work, where the installed surelog finds it.
#
# Under DESTDIR the files are staged elsewhere than where they will be used,
# so the cache would record the staging paths: it is not rebuilt, and the
# installed surelog compiles UVM from its sources.
if(NOT "$ENV{DESTDIR}" STREQUAL "")
  message(STATUS "Precompiled UVM not rebuilt under DESTDIR: "
                 "UVM is compiled from its sources")
  return()
endif()
set(_work "${SURELOG_SHARE}/pkg/.precompile")
execute_process(
  COMMAND "${SURELOG_BINARY}" -nobuiltin -createcache -parse -nocomp -noelab
          +incdir+.+1800.2-2020.3.1/src/ 1800.2-2020.3.1/src/uvm_pkg.sv
          -writepp -mt 0 -o "${_work}"
  WORKING_DIRECTORY "${SURELOG_SHARE}"
  OUTPUT_FILE "${_work}.log"
  ERROR_FILE "${_work}.log"
  RESULT_VARIABLE _result)
file(REMOVE_RECURSE "${_work}")
if(NOT EXISTS "${SURELOG_SHARE}/pkg/work/uvm_pkg.sv.slpa")
  message(WARNING "Precompiling the installed UVM failed: see ${_work}.log")
else()
  file(REMOVE "${_work}.log")
  message(STATUS "Precompiled UVM: ${SURELOG_SHARE}/pkg/work/uvm_pkg.sv.slpa")
endif()
