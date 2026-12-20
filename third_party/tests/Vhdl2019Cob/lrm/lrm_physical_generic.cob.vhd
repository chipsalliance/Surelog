-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.3, LCS-2016-059 generic type
-- classes).
-- VHDL-2019: an entity GENERIC TYPE OF THE PHYSICAL CLASS -- `type P is
-- units <>` -- with a value generic `U : P` of that type, instantiated with
-- two user physical types.  The entity scales its port by the generic
-- unit through P'pos and P'val, reads the result in P's primary unit, and
-- compares two values of P with P's relational operators.  The data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
package phys_pkg is
    type dist_t is range 0 to 1_000_000_000
        units
            um;
            mm = 1000 um;
            m = 1000 mm;
        end units;
    type wt_t is range 0 to 1_000_000
        units
            g;
            kg = 1000 g;
        end units;
end package;

entity lrm_physical_generic_core is
    generic ( type P is units <>;
              U : P );
    port ( k : in natural range 0 to 255;
           n : out natural;
           big : out boolean );
end entity;

architecture rtl of lrm_physical_generic_core is
    constant LIM : P := P'val(100 * P'pos(U));
begin
    process (k) is
        variable v : P;
    begin
        v := P'val(k * P'pos(U));
        n <= P'pos(v);
        big <= v > LIM;
    end process;
end architecture;

use work.phys_pkg.all;

entity lrm_physical_generic is
    port ( k : in natural range 0 to 255 := 3;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_physical_generic is
    signal n1, n2 : natural;
    signal b1, b2 : boolean;
begin
    u1 : entity work.lrm_physical_generic_core
        generic map (P => dist_t, U => mm)
        port map (k => k, n => n1, big => b1);

    u2 : entity work.lrm_physical_generic_core
        generic map (P => wt_t, U => 2 kg)
        port map (k => k, n => n2, big => b2);

    check_1 <= n1 = 1000 * k;
    check_2 <= n2 = 2000 * k;
    check_3 <= b1 = (k > 100) and b2 = (k > 100);
end architecture;
