-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue815.vhd (nvc, GPL-3.0-or-later).
-- A generic package whose generic constant's DEFAULT calls a function of
-- another package with an earlier generic (BAZ := gen_baz(X)), a subtype
-- of the package sized by that generic (BAZ'high downto BAZ'low), the
-- package instantiated in an architecture, and 'value of that subtype
-- from a sized bit-string literal (10D"500").  The signal the test wrote
-- is driven from an `in` port, and each upstream assertion is a
-- check_<n> port that is TRUE for every input value.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist,
-- because of Surelog #4626 ('value is not evaluated).
package bar is
	function gen_baz(l: positive) return bit_vector;
end;

package body bar is
	function gen_baz(l: positive) return bit_vector is begin
		return 10X"240";
	end;
end;

package qux is
	generic (
		X: positive;
		BAZ: bit_vector := work.bar.gen_baz(X)
	);

	subtype baz_t is bit_vector(BAZ'high downto BAZ'low);

	function get_qux(state: baz_t) return baz_t;
end;

package body qux is
	function get_qux(state: baz_t) return baz_t is begin
		return 10D"501";
	end;
end;

entity issue815 is
	port ( sel : in bit := '0';
	       s0_o, s1_o : out bit_vector(9 downto 0);
	       check_1, check_2, check_3 : out boolean );
end;

architecture test of issue815 is
	package pkg is new work.qux generic map (X => 10);
	signal s0, s1: pkg.baz_t;
begin
	s0 <= pkg.baz_t'value(10D"500") when sel = '0' else 10D"7";
	s1 <= pkg.get_qux(s0);
	s0_o <= s0;
	s1_o <= s1;
	check_1 <= pkg.baz_t'length = 10 and pkg.baz_t'high = 9;
	-- the upstream values
	check_2 <= s0 = "0111110100" when sel = '0' else s0 = "0000000111";
	check_3 <= s1 = "0111110101";
end;
