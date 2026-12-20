-- A range choice of an aggregate whose value is no constant (#4764):
-- (2 downto 0 => inv(x)), (3 downto 2 => x and y(0), ...), in a signal and
-- in a variable assignment.  Each position gets a copy of the value of its
-- own; every check_<n> is TRUE for every input.
-- (2 downto 0 => not x) is left out: read_uhdm computes that `not` at the
-- width of the whole aggregate (uhdm2rtlil #2364).  The variable is
-- descending: read_uhdm mirrors a select of an ascending one (#2365).
entity top is
    port ( x : in bit; y : in bit_vector(1 downto 0);
           check_1, check_2, check_3, check_4 : out boolean );
end entity;
architecture a of top is
    function inv(b : bit) return bit is
    begin
        return not b;
    end function;
    signal t : bit_vector(2 downto 0);
    signal z : bit_vector(3 downto 0);
begin
    t <= (2 downto 0 => inv(x));
    z <= (3 downto 2 => x and y(0), 1 downto 0 => x or y(1));
    check_1 <= t = (inv(x), inv(x), inv(x));
    check_2 <= t(2) = not x and t(1) = not x and t(0) = not x;
    check_3 <= z(3) = (x and y(0)) and z(2) = (x and y(0))
               and z(1) = (x or y(1)) and z(0) = (x or y(1));
    process (x, y)
        variable v : bit_vector(3 downto 0);
    begin
        v := (3 downto 2 => x xor y(1), 1 downto 0 => inv(y(0)));
        check_4 <= v(3) = (x xor y(1)) and v(2) = (x xor y(1))
                   and v(1) = not y(0) and v(0) = not y(0);
    end process;
end architecture;
