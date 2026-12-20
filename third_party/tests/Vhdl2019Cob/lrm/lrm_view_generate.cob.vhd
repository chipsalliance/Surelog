-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, 6.5.6.3, LCS-2016-045a).
-- VHDL-2019: MODE VIEW ports in GENERATE statements -- a for generate of
-- entity instances, each one's view port (`view lane_v`) bound to the
-- element s(i) of an array of records, its generic set from the generate
-- parameter; and a for generate of blocks whose ports take the view's
-- 'converse, each one driving the inputs of its lane, with an if generate
-- choosing the drive of the last lane.  The data comes from `in` ports;
-- each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: Surelog reports the blocks' view port map `q =>
-- s(i)`, an element of an array of records, as UH0701 Unsupported
-- statement and leaves the port unbound (Surelog #4757).
package lrm_view_generate_pkg is
    type lane_t is record
        a   : integer range 0 to 255;
        b   : integer range 0 to 255;
        sum : integer range 0 to 2047;
        hi  : boolean;
    end record;
    type lane_arr is array (natural range <>) of lane_t;

    view lane_v of lane_t is
        a, b : in;
        sum, hi : out;
    end view;
end package;

use work.lrm_view_generate_pkg.all;

entity lrm_view_generate_core is
    generic ( K : natural := 0 );
    port ( p : view lane_v );
end entity;

architecture rtl of lrm_view_generate_core is
begin
    p.sum <= p.a + p.b + K;
    p.hi  <= p.a > p.b;
end architecture;

use work.lrm_view_generate_pkg.all;

entity lrm_view_generate is
    port ( x : in integer range 0 to 255 := 7;
           y : in integer range 0 to 255 := 3;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_view_generate is
    constant N : positive := 4;
    signal s : lane_arr(0 to N - 1);
begin
    drv : for i in 0 to N - 1 generate
        b : block
            port ( q : view lane_v'converse of lane_t );
            port map ( q => s(i) );
        begin
            last : if i = N - 1 generate
                q.a <= y;
                q.b <= x;
            else generate
                q.a <= x;
                q.b <= (y + i) mod 256;
            end generate;
        end block;
    end generate;

    lanes : for i in 0 to N - 1 generate
        u : entity work.lrm_view_generate_core
            generic map (K => 2 * i)
            port map (p => s(i));
    end generate;

    check_1 <= s(0).sum = x + y and s(1).sum = x + (y + 1) mod 256 + 2;
    check_2 <= s(2).sum = x + (y + 2) mod 256 + 4 and s(3).sum = x + y + 6;
    check_3 <= s(0).hi = (x > y) and s(3).hi = (y > x);
    check_4 <= s(1).hi = (x > (y + 1) mod 256) and s(2).hi = (x > (y + 2) mod 256);
end architecture;
