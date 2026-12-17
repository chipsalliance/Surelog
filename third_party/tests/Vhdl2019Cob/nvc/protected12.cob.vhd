-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/protected12.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: PRIVATE VARIABLES in a protected type declaration (`private
-- variable c1 : t_counter;`) and ALIASES of their methods in the
-- declaration (`alias inc1 is c1.increment [];`, `alias get1 is c1.get
-- [return natural];`), used from outside the type.  The upstream used a
-- shared variable in a testbench process; here the object is the
-- variable of a clocked process (a protected-type process variable is
-- static), the increments are enabled by `in` ports and a plain counter
-- pair is kept beside it as the reference.  check_<n> ports are TRUE on
-- every cycle.
-- EXPECTED TO FAIL: under -synth Surelog drops the private protected
-- variables as shared variables (#4647), and read_uhdm refuses a
-- protected-type variable inside a protected type (uhdm2rtlil #2200).
entity protected12 is
    port ( clk : in bit := '0';
           e1, e2 : in bit := '0';
           sum_o : out natural;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of protected12 is

    type t_counter is protected
        procedure increment;
        impure function get return natural;
    end protected;

    type t_counter is protected body
        variable count : natural range 0 to 255 := 0;

        procedure increment is
        begin
            count := (count + 1) mod 256;
        end procedure;

        impure function get return natural is
        begin
            return count;
        end function;
    end protected body;

    type t_test is protected
        private variable c1 : t_counter;
        private variable c2 : t_counter;
        alias inc1 is c1.increment [];
        alias inc2 is c2.increment [];
        alias get1 is c1.get [return natural];
        alias get2 is c2.get [return natural];
        impure function sum return natural;
    end protected;

    type t_test is protected body
        impure function sum return natural is
        begin
            return get1 + get2;
        end function;
    end protected body;

    signal g1, g2, s, r1, r2 : natural := 0;
begin

    p: process (clk) is
        variable sv : t_test;
        variable n1, n2 : natural range 0 to 255 := 0;
    begin
        if clk'event and clk = '1' then
            if e1 = '1' then
                sv.inc1;
                n1 := (n1 + 1) mod 256;
            end if;
            if e2 = '1' then
                sv.inc2;
                n2 := (n2 + 1) mod 256;
            end if;
            g1 <= sv.get1;
            g2 <= sv.get2;
            s <= sv.sum;
            r1 <= n1;
            r2 <= n2;
        end if;
    end process;

    sum_o <= s;
    check_1 <= g1 = r1;
    check_2 <= g2 = r2;
    check_3 <= s = r1 + r2;
end architecture;
