-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/lcs2016_i03.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-i03): a SIGNATURE on the formal of a generic map
-- association -- `f1 [integer return integer] => get` -- to tell apart
-- two overloaded generic functions of a block, each mapped to its own
-- overload of `get`; each call of f1 in the block is resolved by its
-- target type.  Values come from `in` ports, and each check_<n> port is
-- TRUE for every input.
-- EXPECTED TO FAIL: Surelog rejects the signature on the generic map
-- formal (Surelog #4679).
entity lcs2016_i03 is
  port ( a : in integer range -1000 to 1000 := 0;
         yi_o : out integer;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lcs2016_i03 is
    function get (x : integer) return integer is
    begin
        return x + 42;
    end function;

    function get (x : integer) return boolean is
    begin
        return x > 0;
    end function;

    function neg (x : integer) return integer is
    begin
        return -x;
    end function;

    signal yi1, yi2 : integer;
    signal yb1 : boolean;
begin

    b1: block is
        generic ( function f1 (x : integer) return integer;
                  function f1 (x : integer) return boolean );
        generic map (
            f1 [integer return integer] => get,
            f1 [integer return boolean] => get );
        port ( p : in integer; qi : out integer; qb : out boolean );
        port map ( p => a, qi => yi1, qb => yb1 );
    begin
        qi <= f1(p);
        qb <= f1(p);
    end block;

    b5: block is
        generic ( function f1 (x : integer) return integer;
                  function f2 (x : integer) return integer );
        generic map ( f1 => get, f2 => neg );
        port ( p : in integer; q : out integer );
        port map ( p => a, q => yi2 );
    begin
        q <= f1(p) + f2(p);
    end block;

    yi_o <= yi1;
    check_1 <= yi1 = a + 42;
    check_2 <= yb1 = (a > 0);
    check_3 <= yi2 = 42;

end architecture;
