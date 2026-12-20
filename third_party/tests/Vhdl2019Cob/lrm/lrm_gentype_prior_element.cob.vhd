-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.3, 6.5.6.2, LCS-2016-059,
-- LCS-2016-086).
-- VHDL-2019: an entity whose generic list declares an ARRAY-CLASS GENERIC
-- TYPE whose element is an EARLIER GENERIC TYPE of the discrete class --
-- `type E is (<>); type A is array (natural range <>) of E` -- with a value
-- generic `Z : E`, ports `v : in A(0 to 3)` and `m : out E`, the entity
-- scanning v with E's relational operators and E'pos.  It is instantiated
-- with an enumeration and with an integer subtype.  The data comes from
-- `in` ports; each check_<n> port is TRUE for every input.
package lrm_gentype_prior_element_pkg is
    type colour_t is (black, red, green, blue, white);
    type colour_vec is array (natural range <>) of colour_t;
    subtype small_t is integer range 0 to 15;
    type small_vec is array (natural range <>) of small_t;
end package;

entity lrm_gentype_prior_element_core is
    generic ( type E is (<>);
              type A is array (natural range <>) of E;
              Z : E );
    port ( v : in A(0 to 3);
           m : out E;
           n : out natural );
end entity;

architecture rtl of lrm_gentype_prior_element_core is
begin
    process (v) is
        variable best : E;
        variable cnt : natural;
    begin
        best := E'low;
        cnt := 0;
        for i in v'range loop
            if v(i) > best then
                best := v(i);
            end if;
            if v(i) /= Z then
                cnt := cnt + E'pos(v(i));
            end if;
        end loop;
        m <= best;
        n <= cnt;
    end process;
end architecture;

use work.lrm_gentype_prior_element_pkg.all;

entity lrm_gentype_prior_element is
    port ( c0, c1, c2, c3 : in colour_t := red;
           s0, s1, s2, s3 : in small_t := 3;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_gentype_prior_element is
    signal cm : colour_t;
    signal sm : small_t;
    signal cn, sn : natural;
    signal cv : colour_vec(0 to 3);
    signal sv : small_vec(0 to 3);

    function maxc (a, b : colour_t) return colour_t is
    begin
        if a > b then return a; else return b; end if;
    end function;

    function pc (c : colour_t) return natural is
    begin
        if c = blue then return 0; else return colour_t'pos(c); end if;
    end function;

    function ps (s : small_t) return natural is
    begin
        if s = 7 then return 0; else return s; end if;
    end function;
begin
    cv <= (c0, c1, c2, c3);
    sv <= (s0, s1, s2, s3);

    u1 : entity work.lrm_gentype_prior_element_core
        generic map (E => colour_t, A => colour_vec, Z => blue)
        port map (v => cv, m => cm, n => cn);

    u2 : entity work.lrm_gentype_prior_element_core
        generic map (E => small_t, A => small_vec, Z => 7)
        port map (v => sv, m => sm, n => sn);

    check_1 <= cm = maxc(maxc(c0, c1), maxc(c2, c3));
    check_2 <= sm = maximum(maximum(s0, s1), maximum(s2, s3));
    check_3 <= cn = pc(c0) + pc(c1) + pc(c2) + pc(c3)
               and sn = ps(s0) + ps(s1) + ps(s2) + ps(s3);
end architecture;
