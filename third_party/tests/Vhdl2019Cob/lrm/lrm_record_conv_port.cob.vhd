-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 9.3.6, 6.5.7.1).
-- VHDL-2019: type conversions between CLOSELY RELATED RECORD types used as
-- PORT ACTUALS -- an input actual `in_rec_t(s)` and an output formal
-- conversion `t_swap(q) => r` -- the records' elements being closely
-- related arrays (std_logic_vector / unsigned) and integer subtypes, and
-- matched by name (t_swap lists y before x), and a signal assignment
-- converting back.  The data comes from `in`
-- ports; each check_<n> port is TRUE for every input.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

package lrm_record_conv_port_pkg is
    type in_rec_t is record
        a : unsigned(7 downto 0);
        n : natural range 0 to 100;
    end record;
    type out_rec_t is record
        x : integer range 0 to 255;
        y : unsigned(7 downto 0);
    end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.lrm_record_conv_port_pkg.all;

entity lrm_record_conv_port_core is
    port ( i : in in_rec_t;
           q : out out_rec_t );
end entity;

architecture rtl of lrm_record_conv_port_core is
begin
    q.x <= to_integer(i.a);
    q.y <= i.a + to_unsigned(i.n, 8);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use work.lrm_record_conv_port_pkg.all;

entity lrm_record_conv_port is
    port ( d : in std_logic_vector(7 downto 0) := x"2A";
           k : in natural range 0 to 100 := 5;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of lrm_record_conv_port is
    type wire_t is record
        a : std_logic_vector(7 downto 0);
        n : integer range 0 to 100;
    end record;
    type t_swap is record
        y : std_logic_vector(7 downto 0);
        x : natural range 0 to 255;
    end record;
    signal s : wire_t;
    signal r : t_swap;
    signal r2 : out_rec_t;
begin
    s <= (a => d, n => k);

    u : entity work.lrm_record_conv_port_core
        port map (i => in_rec_t(s), t_swap(q) => r);

    r2 <= out_rec_t(r);

    check_1 <= r.x = to_integer(unsigned(d));
    check_2 <= r.y = std_logic_vector(unsigned(d) + to_unsigned(k, 8));
    check_3 <= r2.y = unsigned(d) + k and r2.x = to_integer(unsigned(d));
end architecture;
