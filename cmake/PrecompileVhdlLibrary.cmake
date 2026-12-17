# Compiles the VHDL sources of one library into the UHDM a design restores
# when it names a package of that library (see third_party/IEEE/README.md).
#
#   cmake -DSURELOG=<surelog> -DLIBRARY=<lib> -DSOURCE_DIR=<dir with .vhdl>
#         [-DV08_SOURCE_DIR=<dir with .vhdl>]
#         -DWORK_DIR=<scratch dir> -DOUTPUT=<lib>.uhdm
#         -P PrecompileVhdlLibrary.cmake
#
# The sources of V08_SOURCE_DIR are compiled into the same library after
# GHDL's VHDL-2008 filter (libraries/Makefile.inc, SED_V08): a line marked
# `--!V08`, and the lines from `--START-!V08` to `--END-!V08`, are commented
# out.  Those are the declarations that are homographs of std_logic_1164's
# from VHDL-2008 on, where std_logic_vector is a subtype of
# std_ulogic_vector (the Synopsys std_logic_misc).
#
# The sources are copied, under their own names, to src/ next to OUTPUT and
# compiled from there with `--work=<lib>`: they ship with the library
# (install(DIRECTORY pkg)), and the objects restored from it name them.  The
# reader re-roots those paths on the precompiled directory it restores from
# (PrecompiledPaths.h), so that an installed library points to its installed
# sources (#4619).  A V08 source differs from its original only in the lines
# the filter comments out, which hold no object.  Constructs Surelog does not
# model yet (std.textio's LINE in the read / write procedures) are reported
# as errors and leave those subprograms incomplete; the rest of the library
# is usable, so the step succeeds as long as the UHDM is written.
get_filename_component(outdir "${OUTPUT}" DIRECTORY)
set(SRC_DIR "${outdir}/src")
file(REMOVE_RECURSE "${WORK_DIR}" "${SRC_DIR}")
file(MAKE_DIRECTORY "${WORK_DIR}" "${SRC_DIR}")
file(GLOB sources "${SOURCE_DIR}/*.vhdl")
foreach(src ${sources})
  get_filename_component(name "${src}" NAME)
  configure_file("${src}" "${SRC_DIR}/${name}" COPYONLY)
endforeach()
if(V08_SOURCE_DIR)
  file(GLOB sources "${V08_SOURCE_DIR}/*.vhdl")
  foreach(src ${sources})
    get_filename_component(name "${src}" NAME)
    file(READ "${src}" text)
    # One list element per line: protect what a CMake list would split on.
    string(REPLACE ";" "<SEMI>" text "${text}")
    string(REPLACE "\n" ";" lines "${text}")
    set(out "")
    set(skip FALSE)
    foreach(line IN LISTS lines)
      if(line MATCHES "--START-!V08")
        set(skip TRUE)
      endif()
      if(skip OR line MATCHES "--!V08")
        set(line "--${line}")
      endif()
      if(line MATCHES "--END-!V08")
        set(skip FALSE)
      endif()
      string(APPEND out "${line}\n")
    endforeach()
    string(REPLACE "<SEMI>" ";" out "${out}")
    file(WRITE "${SRC_DIR}/${name}" "${out}")
  endforeach()
endif()
file(GLOB sources "${SRC_DIR}/*.vhdl")
list(SORT sources)
execute_process(
  COMMAND "${SURELOG}" -parse -nocache -nobuiltin -noprecompiledcache
          --work=${LIBRARY} ${sources} -o out
  WORKING_DIRECTORY "${WORK_DIR}"
  OUTPUT_FILE "${WORK_DIR}/Precompile.log"
  ERROR_FILE "${WORK_DIR}/Precompile.log")
if(NOT EXISTS "${WORK_DIR}/out/slpp_all/surelog.uhdm")
  message(FATAL_ERROR "Precompiling VHDL library ${LIBRARY} failed: see ${WORK_DIR}/Precompile.log")
endif()
configure_file("${WORK_DIR}/out/slpp_all/surelog.uhdm" "${OUTPUT}" COPYONLY NO_SOURCE_PERMISSIONS)
