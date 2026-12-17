-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1074.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an all-`out` mode view and its 'converse alias as entity
-- port modes, each associated ELEMENT BY ELEMENT with scalar signals
-- (src.sig1 => s1, snk.sig1 => s1).  The source drove a timed sequence;
-- here it drives an `in` port, the sink observes it through `out` ports,
-- and the upstream sink assertions are a check_<n> port that is TRUE for
-- every input value.
package test_pkg is

    type test_record is record
        sig1 : bit;
        sig2 : bit;
    end record;

    view source of test_record is
        sig1 : out;
        sig2 : out;
    end view;

    alias sink is source'converse;

end package;
use work.test_pkg.all;

entity test_source is
    port (
        d   : in test_record;
        src : view source
    );
end entity;

architecture rtl of test_source is
begin

    src <= d;

end architecture;


use work.test_pkg.all;

entity test_sink is
    port (
        snk : view sink;
        q   : out test_record
    );
end entity;

architecture rtl of test_sink is

begin

    q <= snk;

end architecture;

use work.test_pkg.all;
use work.test_source;
use work.test_sink;

entity issue1074 is
    port ( d : in test_record := ('1', '0');
           q : out test_record;
           check_1 : out boolean );
end entity;

architecture rtl of issue1074 is
    signal s1 : bit;
    signal s2 : bit;
    signal q_s : test_record;
begin
    test_source_inst: entity work.test_source
        port map(
            d => d,
            src.sig1 => s1,
            src.sig2 => s2
        );

    test_sink_inst: entity work.test_sink
        port map(
            snk.sig1 => s1,
            snk.sig2 => s2,
            q => q_s
        );

    q <= q_s;
    -- what the sink sees is what the source drove: ('1', '0'), ('0', '1')
    -- and ('1', '1') upstream
    check_1 <= q_s = d and (s1, s2) = d;

end architecture;
