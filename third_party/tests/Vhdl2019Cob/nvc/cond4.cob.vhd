-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/cond4.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: conditional analysis (LRM 24.2) on a USER-defined identifier
-- (USER_DIRECTIVE, set on the command line: Surelog -vhdlcond, nvc -D)
-- and on the standard VHDL_VERSION.  The upstream test failed when the
-- directive was missing; here each branch drives the ports differently,
-- and a check_<n> port is TRUE only when the branches the definitions
-- select were analyzed.
entity cond4 is
    port ( a : in bit_vector(3 downto 0) := "0000";
           y : out bit_vector(3 downto 0);
           check_1, check_2 : out boolean );
end entity;

architecture test of cond4 is
    signal y_s : bit_vector(3 downto 0);
begin

`if USER_DIRECTIVE = "VALID_VALUE" then
    y_s <= not a;
`else
    y_s <= a;
`end

`if VHDL_VERSION = "2019" then
    check_2 <= true;
`elsif VHDL_VERSION = "2008" then
    check_2 <= false;
`else
    check_2 <= false;
`end

    y <= y_s;
    check_1 <= y_s = not a;

end architecture;
