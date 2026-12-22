-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 4.2.2.3, 6.5.2, LCS-2016-045a).
-- VHDL-2019: a MODE VIEW on a SIGNAL PARAMETER of a procedure (`signal p :
-- view req_v`), the view's in elements read and its out elements driven by
-- the procedure: called as a concurrent procedure call on a record signal,
-- on an element of an array of records, and from a process with the
-- 'converse view (written out) for the producer side; plus an ARRAY view
-- parameter (`signal q : view (req_v) of req_arr`) walked over q'range.
-- The data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
-- EXPECTED TO FAIL: check_4 is not proven on read_uhdm's netlist: q(i).op
-- on serve_all's array-view signal parameter is "Could not resolve struct
-- member access" (uhdm2rtlil #2398).
package lrm_view_procedure_param_pkg is
    type req_t is record
        op  : integer range 0 to 255;
        neg : boolean;
        res : integer range -255 to 255;
        ok  : boolean;
    end record;
    type req_arr is array (natural range <>) of req_t;

    view req_v of req_t is
        op, neg : in;
        res, ok : out;
    end view;
    view req_src_v of req_t is
        op, neg : out;
        res, ok : in;
    end view;

    procedure serve (signal p : view req_v; k : integer);
    procedure serve_all (signal q : view (req_v) of req_arr);
end package;

package body lrm_view_procedure_param_pkg is
    procedure serve (signal p : view req_v; k : integer) is
    begin
        if p.neg then
            p.res <= -p.op;
        else
            p.res <= p.op;
        end if;
        p.ok <= p.op >= k;
    end procedure;

    procedure serve_all (signal q : view (req_v) of req_arr) is
    begin
        for i in q'range loop
            q(i).res <= q(i).op / 2;
            q(i).ok <= q(i).neg;
        end loop;
    end procedure;
end package body;

use work.lrm_view_procedure_param_pkg.all;

entity lrm_view_procedure_param is
    port ( a : in integer range 0 to 255 := 77;
           b : in integer range 0 to 255 := 140;
           n : in bit_vector(0 to 3) := "0110";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_view_procedure_param is
    signal r1 : req_t;
    signal ra : req_arr(0 to 1);
    signal rb : req_arr(0 to 2);

    procedure feed (signal p : view req_src_v; x : integer; m : bit) is
    begin
        p.op <= x;
        p.neg <= m = '1';
    end procedure;

    function sgn (x : integer; m : bit) return integer is
    begin
        if m = '1' then return -x; end if;
        return x;
    end function;
begin
    process (a, n) begin feed(r1, a, n(0)); end process;
    serve(r1, 100);

    ra(0).op <= b;
    ra(0).neg <= n(1) = '1';
    ra(1).op <= (a + b) mod 256;
    ra(1).neg <= false;
    serve(ra(0), 0);
    serve(ra(1), 128);

    g : for i in rb'range generate
        rb(i).op <= (a + i * 50) mod 256;
        rb(i).neg <= n(i + 1) = '1';
    end generate;
    serve_all(rb);

    check_1 <= r1.res = sgn(a, n(0)) and r1.ok = (a >= 100);
    check_2 <= ra(0).res = sgn(b, n(1)) and ra(0).ok;
    check_3 <= ra(1).res = (a + b) mod 256 and ra(1).ok = ((a + b) mod 256 >= 128);
    check_4 <= rb(0).res = a / 2 and rb(2).res = ((a + 100) mod 256) / 2
               and rb(1).ok = (n(2) = '1') and rb(2).ok = (n(3) = '1');
end architecture;
