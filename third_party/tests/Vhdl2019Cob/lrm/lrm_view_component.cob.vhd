-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, 6.8, 7.3.2, LCS-2016-045a).
-- VHDL-2019: MODE VIEW ports on a COMPONENT declaration -- a record view
-- (`view bus_v`) and an array view (`view (bus_v) of bus_arr`) -- the
-- component instantiated twice, by named and by positional association,
-- and bound to two different entities by configuration specifications
-- (`for u1 : unit use entity work.lrm_view_component_add;`, `for others`).
-- The data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
package lrm_view_component_pkg is
    type bus_t is record
        req : integer range 0 to 255;
        rsp : integer range 0 to 1023;
    end record;
    type bus_arr is array (natural range <>) of bus_t;

    view bus_v of bus_t is
        req : in;
        rsp : out;
    end view;
end package;

use work.lrm_view_component_pkg.all;

entity lrm_view_component_add is
    port ( m : view bus_v;
           a : view (bus_v) of bus_arr(0 to 1) );
end entity;

architecture rtl of lrm_view_component_add is
begin
    m.rsp <= m.req + 1;
    g : for i in 0 to 1 generate
        a(i).rsp <= a(i).req + m.req;
    end generate;
end architecture;

use work.lrm_view_component_pkg.all;

entity lrm_view_component_mul is
    port ( m : view bus_v;
           a : view (bus_v) of bus_arr(0 to 1) );
end entity;

architecture rtl of lrm_view_component_mul is
begin
    m.rsp <= m.req * 3;
    g : for i in 0 to 1 generate
        a(i).rsp <= a(i).req * 2 + i;
    end generate;
end architecture;

use work.lrm_view_component_pkg.all;

entity lrm_view_component is
    port ( x : in integer range 0 to 255 := 11;
           y : in integer range 0 to 255 := 40;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_view_component is
    component unit is
        port ( m : view bus_v;
               a : view (bus_v) of bus_arr(0 to 1) );
    end component;

    for u1 : unit use entity work.lrm_view_component_add;
    for others : unit use entity work.lrm_view_component_mul;

    signal m1, m2 : bus_t;
    signal a1, a2 : bus_arr(0 to 1);
begin
    m1.req <= x;
    m2.req <= y;
    a1(0).req <= y;
    a1(1).req <= x;
    a2(0).req <= x;
    a2(1).req <= y;

    u1 : component unit port map (m => m1, a => a1);
    u2 : unit port map (m2, a2);

    check_1 <= m1.rsp = x + 1 and m2.rsp = 3 * y;
    check_2 <= a1(0).rsp = y + x and a1(1).rsp = 2 * x;
    check_3 <= a2(0).rsp = 2 * x and a2(1).rsp = 2 * y + 1;
    check_4 <= m1.req = x and a2(1).req = y;
end architecture;
