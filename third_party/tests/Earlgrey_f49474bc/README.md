# Earlgrey_f49474bc

The OpenTitan `top_earlgrey` chip top, from
[lowRISC/opentitan](https://github.com/lowRISC/opentitan) at commit
`f49474bc89c3ce8a99536329a1e16bf22936da37` (the commit caliptra-ss fetches).

Only the files the elaboration of `top_earlgrey` needs are kept, at their
upstream paths: the 609 sources listed in `top_earlgrey.f` (in compilation
order, packages first) and every file they `` `include ``.

`SYNTHESIS` is defined, which keeps the DV / DPI models and the assertion
bodies out.  `-noinfo` keeps the golden log to the messages the regression
counts (the elaboration prints ~96k `Compile generate block` INFO lines).

Licensed under the Apache License 2.0, see `LICENSE`.

Replaces `Earlgrey_Verilator_01_05_21` (a January 2021 snapshot).
