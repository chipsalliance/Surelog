# GhdlSanity

GHDL's sanity, VPI and VHPI tests (testsuite/sanity, vpi, vhpi).

- Source: https://github.com/ghdl/ghdl
- Commit: 61483123d0783ffc793c83575b4c7aedeb2530c6
- License: GPL-2.0-or-later (see COPYING.md). The files are unmodified copies;
  only the VHDL sources are kept.

Each VHDL file is one entry of `batch.txt`, compiled through the VHDL -> UHDM
builder with the files of its directory that declare the design units it
names. `order.txt` is the order in which the upstream `testsuite.sh` of each
directory analyzes its files (the scripts themselves are not kept); it
decides which file provides a unit that several declare. Both are generated
by:

    python3 ../../../tests/create_vhdl_batch.py --testsuite <ghdl>/testsuite sanity vpi vhpi
