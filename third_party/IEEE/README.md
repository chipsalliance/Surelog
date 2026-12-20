# IEEE 1076 VHDL packages

The VHDL sources of the IEEE library packages that synthesis uses, from the
IEEE P1076 Working Group's open source repository
https://opensource.ieee.org/vasg/Packages, commit
`dc691c8cf8a7365dd1d60895818631320996e983` (2022-05-09), unmodified.
Apache License 2.0: see `LICENSE` and `AUTHORS.md`.

| package | file(s) |
|---|---|
| `ieee.std_logic_1164` | `std_logic_1164.vhdl`, `std_logic_1164-body.vhdl` |
| `ieee.numeric_std` | `numeric_std.vhdl`, `numeric_std-body.vhdl` |
| `ieee.numeric_bit` | `numeric_bit.vhdl`, `numeric_bit-body.vhdl` |
| `ieee.numeric_std_unsigned` | `numeric_std_unsigned.vhdl`, `numeric_std_unsigned-body.vhdl` |
| `ieee.numeric_bit_unsigned` | `numeric_bit_unsigned.vhdl`, `numeric_bit_unsigned-body.vhdl` |
| `ieee.math_real` | `math_real.vhdl`, `math_real-body.vhdl` |
| `ieee.math_complex` | `math_complex.vhdl`, `math_complex-body.vhdl` |

| `ieee.std_logic_textio` | `std_logic_textio.vhdl`: empty since VHDL-2008, whose `std_logic_1164` declares its operations |

## The Synopsys packages (`synopsys/`)

`ieee.std_logic_arith`, `ieee.std_logic_unsigned`, `ieee.std_logic_signed`
and `ieee.std_logic_misc` are not IEEE standards, but designs have used them
for thirty years and every VHDL tool puts them in library `ieee`.  The files
are Synopsys's, copied unmodified from GHDL's `libraries/synopsys`
(https://github.com/ghdl/ghdl, commit
`5146242fef9b08d1d7eadd10eacb6de6b6728ea6`).  Their notice permits it:

    Copyright (c) 1990, 1991, 1992 by Synopsys, Inc.  All rights reserved.
    This source file may be used and distributed without restriction
    provided that this copyright statement is not removed from the file
    and that any derivative work contains this copyright notice.

They are compiled into the precompiled `ieee` library with GHDL's VHDL-2008
filter (`cmake/PrecompileVhdlLibrary.cmake`): the `std_logic_misc`
declarations marked `--!V08` are homographs of `std_logic_1164`'s from 2008
on, and are commented out.  As in nvc, and unlike GHDL (`-fsynopsys`), no
option is needed to use them.  The Synopsys `std_logic_textio` is not
included: its procedures are in `std_logic_1164` since VHDL-2008.

The fixed and floating point packages are in `ieee/generic/`, from the same
repository (the copies `third_party/tests/IeeeVhdlPackages` carries),
unmodified: `fixed_float_types`, the generic packages
`fixed_generic_pkg` and `float_generic_pkg` with their bodies, and their
standard instances `fixed_pkg` and `float_pkg`.  A generic package is built
only by an instantiation, with that instantiation's actuals, from its parse
tree, which a precompiled library does not keep.  So these are not
precompiled: the build copies them to `bin/pkg/ieee/`, and a design that
names one has it analyzed from there (unless `-noprecompiledcache` is
given).

The `PrecompileIEEE` build step compiles them into library `ieee` and keeps
the UHDM as `bin/pkg/ieee/ieee.uhdm`.  A design that names an `ieee`
package without providing its sources gets it from there (unless
`-noprecompiledcache` is given): the subprograms, with their bodies, and
the constants.  The logic types themselves (std_ulogic, std_logic, their
vectors, signed, unsigned) stay Surelog's predefined types.

The sources it is compiled from ship beside it, in `bin/pkg/ieee/src`
(`share/surelog/pkg/ieee/src` once installed), and the restored objects
name them there: the reader re-roots their paths on the directory the
library is restored from.

## Library `std`

`std/reflection.vhdl` is the declaration of `std.reflection` (VHDL-2019),
from the same repository and commit, unmodified.  The package has no VHDL
body -- the tool implements it -- so there is nothing to precompile: the
build copies the declaration to `bin/pkg/std/reflection.vhdl`, and a design
that names `std.reflection` has it analyzed from there (unless
`-noprecompiledcache` is given).

`std/env.vhdl` is the declaration of `std.env` (VHDL-2019), from the same
repository and commit, unmodified.  `std/env-body.vhdl` is not the Working
Group's: it is written for Surelog from IEEE Std 1076-2019 16.5, under the
Apache License 2.0, and gives a body only to the subprograms whose result
follows from their parameters: the UTC calendar arithmetic on `TIME_RECORD`
(`"+"`, `"-"`, `EPOCH`, `GMTIME` of a `REAL`), `TO_STRING`, and the
conversions between `TIME` and `REAL`.  The others (`STOP`, `FINISH`, the
clock, the local time zone, the environment, the file system, the call path,
the assertion state) are the tool's.  The build copies both to `bin/pkg/std/`,
and a design that names `std.env` has them analyzed from there.  Under
`-synth`, a call of the tool-information functions (`TOOL_NAME`, ...) is the
string constant of the conditional analysis identifier of the same name.

The types of `std.standard` and `std.textio` are Surelog's predefined types,
and so are `std.env`'s when its source is not analyzed
(`-noprecompiledcache`).
