-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1381.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: std.env's TIME_RECORD and DAYOFWEEK types: a positional
-- aggregate of the record (the upstream tr3), its fields read by name, a
-- named aggregate built from `in` ports, and DAYOFWEEK's 'pos / 'val.
-- Upstream read the local time and printed it; here the fields come from
-- `in` ports, and each check_<n> port is TRUE for every input.
use std.env.all;

entity issue1381 is
  port ( h : in natural range 0 to 23 := 0;
         d : in natural range 0 to 6 := 0;
         hour_o : out natural;
         check_1, check_2, check_3 : out boolean );
end entity;

architecture arch of issue1381 is
    constant tr3 : time_record := (832078,39,35,10,17,0,2026,saturday,16);
    signal tr : time_record;
begin
    tr <= (microsecond => 0, second => 0, minute => 30, hour => h,
           day => 1, month => 2, year => 2025,
           weekday => dayofweek'val(d), dayofyear => 59);
    hour_o <= tr.hour;
    check_1 <= tr3.year = 2026 and tr3.month = 0 and tr3.day = 17
               and tr3.hour = 10 and tr3.minute = 35 and tr3.second = 39
               and tr3.microsecond = 832078 and tr3.weekday = saturday
               and tr3.dayofyear = 16;
    check_2 <= tr.hour = h and dayofweek'pos(tr.weekday) = d
               and tr.minute = 30 and tr.year = 2025;
    check_3 <= (tr.weekday = sunday) = (d = 0)
               and (tr.weekday = saturday) = (d = 6)
               and dayofweek'pos(saturday) = 6;
end architecture;
