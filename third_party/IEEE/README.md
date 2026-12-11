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

Not included: the fixed and floating point packages (they are package
generics instantiations) and `std_logic_textio`.

The `PrecompileIEEE` build step compiles them into library `ieee` and keeps
the UHDM as `bin/pkg/ieee/ieee.uhdm`.  A design that names an `ieee`
package without providing its sources gets it from there (unless
`-noprecompiledcache` is given): the subprograms, with their bodies, and
the constants.  The logic types themselves (std_ulogic, std_logic, their
vectors, signed, unsigned) stay Surelog's predefined types.

## Library `std`

`std/reflection.vhdl` is the declaration of `std.reflection` (VHDL-2019),
from the same repository and commit, unmodified.  The package has no VHDL
body -- the tool implements it -- so there is nothing to precompile: the
build copies the declaration to `bin/pkg/std/reflection.vhdl`, and a design
that names `std.reflection` has it analyzed from there (unless
`-noprecompiledcache` is given).  The types of `std.standard`, `std.textio`
and `std.env` are Surelog's predefined types.
