# Compiles the VHDL sources of one library into the UHDM a design restores
# when it names a package of that library (see third_party/IEEE/README.md).
#
#   cmake -DSURELOG=<surelog> -DLIBRARY=<lib> -DSOURCE_DIR=<dir with .vhdl>
#         -DWORK_DIR=<scratch dir> -DOUTPUT=<lib>.uhdm
#         -P PrecompileVhdlLibrary.cmake
#
# The sources are copied under names a library map accepts (no '-'), then
# compiled with `library <lib> src/*.vhdl;`.  Constructs Surelog does not
# model yet (std.textio's LINE in the read / write procedures) are reported
# as errors and leave those subprograms incomplete; the rest of the library
# is usable, so the step succeeds as long as the UHDM is written.
file(REMOVE_RECURSE "${WORK_DIR}")
file(MAKE_DIRECTORY "${WORK_DIR}/src")
file(GLOB sources "${SOURCE_DIR}/*.vhdl")
foreach(src ${sources})
  get_filename_component(name "${src}" NAME)
  string(REPLACE "-" "_" name "${name}")
  configure_file("${src}" "${WORK_DIR}/src/${name}" COPYONLY)
endforeach()
file(WRITE "${WORK_DIR}/${LIBRARY}.map" "library ${LIBRARY} src/*.vhdl;\n")
execute_process(
  COMMAND "${SURELOG}" -parse -nocache -nobuiltin -noprecompiledcache
          -map "${LIBRARY}.map" -o out
  WORKING_DIRECTORY "${WORK_DIR}"
  OUTPUT_FILE "${WORK_DIR}/Precompile.log"
  ERROR_FILE "${WORK_DIR}/Precompile.log")
if(NOT EXISTS "${WORK_DIR}/out/slpp_all/surelog.uhdm")
  message(FATAL_ERROR "Precompiling VHDL library ${LIBRARY} failed: see ${WORK_DIR}/Precompile.log")
endif()
get_filename_component(outdir "${OUTPUT}" DIRECTORY)
file(MAKE_DIRECTORY "${outdir}")
configure_file("${WORK_DIR}/out/slpp_all/surelog.uhdm" "${OUTPUT}" COPYONLY NO_SOURCE_PERMISSIONS)
