-- std.env's calendar functions (VHDL-2019 16.5, #4733): subprograms of
-- the package std.env with bodies, so "+" and "-" on TIME_RECORD bind to
-- them like any library function.  nvc runs every check TRUE.
use std.env.all;

entity dut is
  port (check_1, check_2, check_3, check_4, check_5, check_6, check_7,
        check_8, check_9 : out boolean);
end entity;

architecture rtl of dut is
  -- 2000-02-29 00:00:00.5 UTC, a Tuesday.
  constant T0 : time_record := gmtime(951782400.5);
  -- Into March.
  constant T1 : time_record := T0 + 86400.0;
  -- Back across the year, a negative delta written as a subtraction.
  constant T2 : time_record := T0 - 5097601.5;
  -- A negative delta, DELTA first.
  constant T3 : time_record := -1.0 + T0;
  -- The last second of 2037, and one more.
  constant T4 : time_record := gmtime(2145916799.0) + 1.0;
  constant T5 : time_record := gmtime(0.0);
begin
  check_1 <= T0.year = 2000 and T0.month = 1 and T0.day = 29 and
             T0.weekday = tuesday and T0.dayofyear = 59 and
             T0.microsecond = 500000;
  check_2 <= T1.month = 2 and T1.day = 1 and T1.weekday = wednesday and
             T1.dayofyear = 60;
  check_3 <= T2.year = 1999 and T2.month = 11 and T2.day = 31 and
             T2.hour = 23 and T2.second = 59 and T2.microsecond = 0 and
             T2.dayofyear = 364;
  check_4 <= T3.year = 2000 and T3.month = 1 and T3.day = 28 and
             T3.hour = 23 and T3.minute = 59 and T3.second = 59;
  check_5 <= T4.year = 2038 and T4.month = 0 and T4.day = 1 and
             T4.weekday = friday and T4.dayofyear = 0;
  check_6 <= T1 - T0 = 86400.0 and epoch(T0) = 951782400.5;
  check_7 <= to_string(T0, 3) = "2000-02-29T00:00:00.500";
  check_8 <= T5.year = 1970 and T5.month = 0 and T5.day = 1 and
             T5.weekday = thursday;
  check_9 <= time_to_seconds(1500 ms) = 1.5 and seconds_to_time(2.25) = 2250 ms;
end architecture;
