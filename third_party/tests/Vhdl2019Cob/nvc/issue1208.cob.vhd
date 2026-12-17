-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1208.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a mode view of a record of records whose elements are
-- themselves views (slave : view bus_slave, master : view bus_master,
-- bus_slave being bus_master'converse), as a BLOCK port associated element
-- by element (double.slave => bs, double.master => bm).  The upstream
-- delays (after 1 ps) are dropped; the signals the test drove are `in`
-- ports and each upstream assertion is a check_<n> port that is TRUE for
-- every input value.
entity issue1208 is
    port ( bm_ack, bs_valid : in bit := '0';
           bm_valid, bs_ack : out bit;
           check_1, check_2 : out boolean );
end entity;

architecture test of issue1208 is
    type bus_t is record
        valid : bit;
        ack   : bit;
    end record;

    view bus_master of bus_t is
        valid : out;
        ack   : in;
    end view;

    alias bus_slave is bus_master'converse;

    type doublebus_t is record
        slave, master : bus_t;
    end record;

    view double_master of doublebus_t is
        slave  : view bus_slave;
        master : view bus_master;
    end view;

    signal bs, bm : bus_t;
begin
    bm.ack <= bm_ack;
    bs.valid <= bs_valid;

    b : block is
        port (double : view double_master);
        port map (
            double.slave  => bs,
            double.master => bm
        );
    begin
        double.slave.ack <= double.slave.valid;
        double.master.valid <= double.master.ack;
    end block;

    bm_valid <= bm.valid;
    bs_ack <= bs.ack;

    check_1 <= bm.valid = bm_ack and bs.ack = bs_valid;
    -- the upstream values after bm.ack <= '1', then bs.valid <= '1'
    check_2 <= (bm.valid = '1' and bs.ack = bs_valid) when bm_ack = '1' else
               (bm.valid = '0' and bs.ack = '0') when bs_valid = '0' else
               true;
end architecture;
