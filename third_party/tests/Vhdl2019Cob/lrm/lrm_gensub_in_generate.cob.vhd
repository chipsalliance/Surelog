-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.4, 11.8, LCS-2016-049).
-- VHDL-2019: GENERIC SUBPROGRAM INSTANCES declared in the declarative
-- region of a FOR GENERATE and of an IF GENERATE alternative, their
-- generic actuals read from the generate parameter (a different instance
-- per iteration), the uninstantiated subprogram declared with the
-- `parameter` keyword before its formals, and a procedure instance that
-- writes an out formal.  The data comes from `in` ports; each check_<n>
-- port is TRUE for every input.
entity lrm_gensub_in_generate is
    generic ( WIDE : boolean := true );
    port ( a : in integer range 0 to 255 := 9;
           b : in integer range 0 to 255 := 31;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_gensub_in_generate is
    function affine generic ( M : integer; C : integer := 0 )
        parameter ( x : integer ) return integer is
    begin
        return M * x + C;
    end function;

    procedure split generic ( S : natural )
        parameter ( x : in integer; hi, lo : out integer ) is
    begin
        hi := x / 2**S;
        lo := x mod 2**S;
    end procedure;

    type ivec is array (0 to 3) of integer;
    signal y : ivec := (others => 0);
    signal his, los : ivec := (others => 0);
    signal w : integer := 0;
begin
    g : for i in 0 to 3 generate
        function f is new affine generic map (M => i + 1, C => 10 * i);
        procedure sp is new split generic map (S => i + 1);
    begin
        y(i) <= f(a);
        process (b)
            variable h, l : integer;
        begin
            sp(b, h, l);
            his(i) <= h;
            los(i) <= l;
        end process;
    end generate;

    gw : if WIDE generate
        function f is new affine generic map (M => 256);
    begin
        w <= f(b) + a;
    else generate
        w <= 0;
    end generate;

    check_1 <= y(0) = a and y(1) = 2 * a + 10 and y(2) = 3 * a + 20 and y(3) = 4 * a + 30;
    check_2 <= his(0) * 2 + los(0) = b and his(3) * 16 + los(3) = b and los(2) < 8 and his(1) = b / 4;
    check_3 <= w = 256 * b + a;
end architecture;
