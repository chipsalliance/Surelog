find_package(Java QUIET COMPONENTS Runtime)

# Find ANTLR (antlr-runtime/include, libantlr-runtime.a, antlr.jar)
# This module defines:
# ANTLR_JAR_LOCATION, directory containing jar
# ANTLR_INCLUDE_DIR, directory containing headers
# ANTLR_LIBRARY, path to static library
#
# this might fail
# https://gitlab.kitware.com/cmake/cmake/issues/19120

# ANTLR JAR HANDLING
#
# Search order, first hit wins:
#   1. ANTLR_JAR_LOCATION if already set (command line or cache).
#   2. The CLASSPATH environment variable: Java's standard way to say where
#      jars are (NixOS, for one, puts the ANTLR jar only there). An entry may
#      name the jar itself or a directory holding it.
#   3. The usual install directories, accepting any antlr-4.<minor>.<patch>
#      complete jar, highest version first, rather than a fixed list of exact
#      versions.
#   4. The generic names (antlr.jar, antlr4.jar, ...) some distributions use.

# Sets out_var to the highest-versioned antlr-4.*-complete.jar among the given
# files, or leaves it unset when none qualifies.
function(_antlr_pick_highest_jar out_var)
  set(_best "")
  set(_best_version "")
  foreach(_jar IN LISTS ARGN)
    get_filename_component(_name "${_jar}" NAME)
    if(_name MATCHES "^antlr-(4\\.[0-9]+(\\.[0-9]+)*)-complete\\.jar$")
      set(_version "${CMAKE_MATCH_1}")
      if(_best STREQUAL "" OR _version VERSION_GREATER _best_version)
        set(_best "${_jar}")
        set(_best_version "${_version}")
      endif()
    endif()
  endforeach()
  if(NOT _best STREQUAL "")
    set(${out_var} "${_best}" PARENT_SCOPE)
  endif()
endfunction()

if(NOT ANTLR_JAR_LOCATION AND DEFINED ENV{CLASSPATH})
  # CMake treats ';' as its list separator; on Unix CLASSPATH entries are
  # separated by ':', on Windows by ';' (and ':' can occur in a drive letter).
  set(_antlr_classpath "$ENV{CLASSPATH}")
  if(NOT WIN32)
    string(REPLACE ":" ";" _antlr_classpath "${_antlr_classpath}")
  endif()
  set(_antlr_candidates "")
  foreach(_entry IN LISTS _antlr_classpath)
    if(_entry STREQUAL "")
      continue()
    endif()
    file(TO_CMAKE_PATH "${_entry}" _entry)
    if(IS_DIRECTORY "${_entry}")
      file(GLOB _found "${_entry}/antlr-4.*-complete.jar")
      list(APPEND _antlr_candidates ${_found})
    elseif(EXISTS "${_entry}")
      get_filename_component(_name "${_entry}" NAME)
      if(_name MATCHES "^antlr-4\\..*-complete\\.jar$")
        list(APPEND _antlr_candidates "${_entry}")
      elseif(_name MATCHES "^antlr(4|-4|-complete)?\\.jar$"
             AND NOT _antlr_generic_classpath_jar)
        # A generic name carries no version: keep the first one as a fallback.
        set(_antlr_generic_classpath_jar "${_entry}")
      endif()
    endif()
  endforeach()
  _antlr_pick_highest_jar(_antlr_found ${_antlr_candidates})
  if(NOT _antlr_found AND _antlr_generic_classpath_jar)
    set(_antlr_found "${_antlr_generic_classpath_jar}")
  endif()
  if(_antlr_found)
    set(ANTLR_JAR_LOCATION "${_antlr_found}" CACHE FILEPATH "ANTLR complete jar" FORCE)
  endif()
endif()

if(NOT ANTLR_JAR_LOCATION)
  set(_antlr_jar_dirs
      /usr /usr/local /usr/local/share /usr/local/share/java /usr/local/lib
      /usr/share /usr/share/java /usr/local/Homebrew $ENV{HOME}/homebrew
      /usr/local/homebrew/Cellar /opt/homebrew/Cellar)
  set(_antlr_candidates "")
  foreach(_dir IN LISTS _antlr_jar_dirs)
    file(GLOB _found
         "${_dir}/antlr-4.*-complete.jar"
         "${_dir}/antlr/antlr-4.*-complete.jar"
         "${_dir}/4.*/antlr-4.*-complete.jar"
         "${_dir}/antlr/4.*/antlr-4.*-complete.jar"
         # Homebrew: Cellar/antlr/<version>/antlr-<version>-complete.jar
         "${_dir}/antlr/4.*/libexec/antlr-4.*-complete.jar")
    list(APPEND _antlr_candidates ${_found})
  endforeach()
  _antlr_pick_highest_jar(_antlr_found ${_antlr_candidates})
  if(_antlr_found)
    set(ANTLR_JAR_LOCATION "${_antlr_found}" CACHE FILEPATH "ANTLR complete jar" FORCE)
  endif()
endif()

if(NOT ANTLR_JAR_LOCATION)
  find_file(ANTLR_JAR_LOCATION
            NAMES antlr-complete.jar antlr.jar antlr4.jar antlr-4.jar
            HINTS ${_antlr_jar_dirs}
            PATH_SUFFIXES antlr
            NO_CMAKE_SYSTEM_PATH
            NO_SYSTEM_ENVIRONMENT_PATH)
endif()
message("ANTLR Jar: ${ANTLR_JAR_LOCATION}")

if(ANTLR_JAR_LOCATION AND Java_JAVA_EXECUTABLE)
  execute_process(
      COMMAND ${Java_JAVA_EXECUTABLE} -jar ${ANTLR_JAR_LOCATION}
      OUTPUT_VARIABLE ANTLR_COMMAND_OUTPUT
      ERROR_VARIABLE ANTLR_COMMAND_ERROR
      RESULT_VARIABLE ANTLR_COMMAND_RESULT
      OUTPUT_STRIP_TRAILING_WHITESPACE)

  if(ANTLR_COMMAND_RESULT EQUAL 0)
    string(REGEX MATCH "Version [0-9]+(\\.[0-9]+)*" ANTLR_VERSION ${ANTLR_COMMAND_OUTPUT})
    string(REPLACE "Version " "" ANTLR_VERSION ${ANTLR_VERSION})
  else()
    message(
        SEND_ERROR
        "Command '${Java_JAVA_EXECUTABLE} -jar ${ANTLR_JAR_LOCATION}' "
        "failed with the output '${ANTLR_COMMAND_ERROR}'")
  endif()

  macro(ANTLR_TARGET Name InputFile)
    set(ANTLR_OPTIONS LEXER PARSER LISTENER VISITOR)
    set(ANTLR_ONE_VALUE_ARGS PACKAGE OUTPUT_DIRECTORY DEPENDS_ANTLR)
    set(ANTLR_MULTI_VALUE_ARGS COMPILE_FLAGS DEPENDS)
    cmake_parse_arguments(ANTLR_TARGET
                          "${ANTLR_OPTIONS}"
                          "${ANTLR_ONE_VALUE_ARGS}"
                          "${ANTLR_MULTI_VALUE_ARGS}"
                          ${ARGN})

    set(ANTLR_${Name}_INPUT ${InputFile})

    get_filename_component(ANTLR_INPUT ${InputFile} NAME_WE)

    if(ANTLR_TARGET_OUTPUT_DIRECTORY)
      set(ANTLR_${Name}_OUTPUT_DIR ${ANTLR_TARGET_OUTPUT_DIRECTORY})
    else()
      set(ANTLR_${Name}_OUTPUT_DIR
          ${CMAKE_CURRENT_BINARY_DIR}/antlr4cpp_generated_src/${ANTLR_INPUT})
    endif()

    unset(ANTLR_${Name}_CXX_OUTPUTS)

    if((ANTLR_TARGET_LEXER AND NOT ANTLR_TARGET_PARSER) OR
       (ANTLR_TARGET_PARSER AND NOT ANTLR_TARGET_LEXER))
      list(APPEND ANTLR_${Name}_CXX_OUTPUTS
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}.cpp)
      set(ANTLR_${Name}_OUTPUTS
          ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}.interp
          ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}.tokens)
    else()
      list(APPEND ANTLR_${Name}_CXX_OUTPUTS
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Lexer.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Lexer.cpp
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Parser.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Parser.cpp)
      list(APPEND ANTLR_${Name}_OUTPUTS
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Lexer.interp
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Lexer.tokens)
    endif()

    if(ANTLR_TARGET_LISTENER)
      list(APPEND ANTLR_${Name}_CXX_OUTPUTS
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}BaseListener.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}BaseListener.cpp
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Listener.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Listener.cpp)
      list(APPEND ANTLR_TARGET_COMPILE_FLAGS -listener)
    endif()

    if(ANTLR_TARGET_VISITOR)
      list(APPEND ANTLR_${Name}_CXX_OUTPUTS
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}BaseVisitor.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}BaseVisitor.cpp
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Visitor.h
           ${ANTLR_${Name}_OUTPUT_DIR}/${ANTLR_INPUT}Visitor.cpp)
      list(APPEND ANTLR_TARGET_COMPILE_FLAGS -visitor)
    endif()

    if(ANTLR_TARGET_PACKAGE)
      list(APPEND ANTLR_TARGET_COMPILE_FLAGS -package ${ANTLR_TARGET_PACKAGE})
    endif()

    list(APPEND ANTLR_${Name}_OUTPUTS ${ANTLR_${Name}_CXX_OUTPUTS})

    if(ANTLR_TARGET_DEPENDS_ANTLR)
      if(ANTLR_${ANTLR_TARGET_DEPENDS_ANTLR}_INPUT)
        list(APPEND ANTLR_TARGET_DEPENDS
             ${ANTLR_${ANTLR_TARGET_DEPENDS_ANTLR}_INPUT})
        list(APPEND ANTLR_TARGET_DEPENDS
             ${ANTLR_${ANTLR_TARGET_DEPENDS_ANTLR}_OUTPUTS})
      else()
        message(SEND_ERROR
                "ANTLR target '${ANTLR_TARGET_DEPENDS_ANTLR}' not found")
      endif()
    endif()

    add_custom_command(
        OUTPUT ${ANTLR_${Name}_OUTPUTS}
        COMMAND ${Java_JAVA_EXECUTABLE} -jar ${ANTLR_JAR_LOCATION}
                ${InputFile}
                -o ${ANTLR_${Name}_OUTPUT_DIR}
                -no-listener
                -Dlanguage=Cpp
                ${ANTLR_TARGET_COMPILE_FLAGS}
        DEPENDS ${InputFile}
                ${ANTLR_TARGET_DEPENDS}
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
        COMMENT "Building ${Name} with ANTLR ${ANTLR_VERSION}")
  endmacro(ANTLR_TARGET)

endif(ANTLR_JAR_LOCATION AND Java_JAVA_EXECUTABLE)

# ANTLR INCLUDE AND LIB
find_path(ANTLR_INCLUDE_DIR antlr4-runtime.h
  PATHS ${ANTLR_ROOT}/include
  HINTS /usr /usr/include /usr/local /usr/local/include /usr/local/Homebrew /usr/local/Homebrew/include  ~/homebrew ~/homebrew/include /opt/homebrew /opt/homebrew/include
  PATH_SUFFIXES antlr-runtime antlr4-runtime
  NO_CMAKE_SYSTEM_PATH
  NO_SYSTEM_ENVIRONMENT_PATH)

find_path(ANTLR_LIB_DIR 
  NAMES libantlr4-runtime.a libantlr-runtime.a antlr_static.a antlr-static.a libantlr4-runtimeo.so libantlr-runtime.so antlr4.so antlr.so libantlr4-runtime.dylib libantlr-runtime.dylb antlr4.dylib antlr.dylib
  PATHS ${ANTLR_ROOT}/lib
  HINTS /usr /usr/local /usr/local/Homebrew ~/homebrew/ /opt/homebrew/
  PATH_SUFFIXES lib antlr-runtime antlr-runtime/lib lib/antlr-runtime
  NO_CMAKE_SYSTEM_PATH
  NO_SYSTEM_ENVIRONMENT_PATH)

if(BUILD_SHARED_LIBS)
  find_file(ANTLR_LIBRARY
    NAMES libantlr4-runtime.so libantlr-runtime.so antlr4.so antlr.so libantlr4-runtime.dylib libantlr-runtime.dylb antlr4.dylib antlr.dylib
    PATHS ${ANTLR_LIB_DIR}
    HINTS /usr /usr/local /usr/share /user/share/java /usr/local/Homebrew ~/homebrew/ /opt/homebrew/
    PATH_SUFFIXES lib antlr-runtime antlr-runtime/lib lib/antlr-runtime
    NO_CMAKE_SYSTEM_PATH
    NO_SYSTEM_ENVIRONMENT_PATH)
else()
  find_file(ANTLR_LIBRARY
    NAMES libantlr4-runtime.a libantlr-runtime.a antlr_static.a antlr-static.a 
    PATHS ${ANTLR_LIB_DIR}
    HINTS /usr /usr/local /usr/share /usr/share/java /usr/local/Homebrew ~/homebrew/ /opt/homebrew/
    PATH_SUFFIXES lib antlr-runtime antlr-runtime/lib lib/antlr-runtime
    NO_CMAKE_SYSTEM_PATH
    NO_SYSTEM_ENVIRONMENT_PATH)
endif()

include(FindPackageHandleStandardArgs)
find_package_handle_standard_args(
    ANTLR
    REQUIRED_VARS ANTLR_JAR_LOCATION Java_JAVA_EXECUTABLE ANTLR_INCLUDE_DIR ANTLR_LIBRARY 
    VERSION_VAR ANTLR_VERSION)

