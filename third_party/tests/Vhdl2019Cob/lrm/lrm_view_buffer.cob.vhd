-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.5.2, LCS-2016-045a).
-- VHDL-2019: a MODE VIEW whose element modes include BUFFER -- an output
-- the entity reads back -- (`cnt : buffer`, `flag : buffer` beside `d :
-- in` and `sum : out`), the entity reading its own buffer elements to
-- compute the other outputs, and a second view, the driver's side, for a
-- block port that drives the view's input.  The data comes from `in` ports; each
-- check_<n> port is TRUE for every input.
package lrm_view_buffer_pkg is
    type acc_t is record
        d    : integer range 0 to 15;
        cnt  : integer range 0 to 31;
        flag : boolean;
        sum  : integer range 0 to 63;
    end record;

    view acc_v of acc_t is
        d          : in;
        cnt, flag  : buffer;
        sum        : out;
    end view;

    -- the driver's side, written out: nvc 1.23.1 gives the 'converse of a
    -- buffer element a driver, not the `in` mode of LRM 6.5.2
    view acc_src_v of acc_t is
        d                : out;
        cnt, flag, sum   : in;
    end view;
end package;

use work.lrm_view_buffer_pkg.all;

entity lrm_view_buffer_core is
    port ( p : view acc_v );
end entity;

architecture rtl of lrm_view_buffer_core is
begin
    p.cnt  <= p.d * 2;
    p.flag <= p.d > 7;
    -- the buffer elements are read back
    p.sum  <= p.cnt + 1 when p.flag else p.cnt;
end architecture;

use work.lrm_view_buffer_pkg.all;

entity lrm_view_buffer is
    port ( x : in integer range 0 to 15 := 9;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_view_buffer is
    signal s : acc_t;
begin
    src : block
        port ( q : view acc_src_v of acc_t );
        port map ( q => s );
    begin
        q.d <= x;
    end block;

    u : entity work.lrm_view_buffer_core port map (p => s);

    check_1 <= s.d = x;
    check_2 <= s.cnt = 2 * x;
    check_3 <= s.flag = (x > 7);
    check_4 <= s.sum = 2 * x + 1 when x > 7 else s.sum = 2 * x;
end architecture;
