-- -----------------------------------------------------------------
--
-- Package body of STD.ENV (IEEE Std 1076-2019, 16.5) for Surelog.
--
-- Copyright 2026 The Surelog authors.  Licensed under the Apache
-- License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
--
-- Written for Surelog from the standard; it is not the IEEE P1076
-- Working Group's file.  Only the subprograms whose result follows from
-- their parameters have a body here: the UTC calendar arithmetic on
-- TIME_RECORD and the conversions between TIME and REAL.  The others
-- (STOP, FINISH, the clock, the local time zone, the environment, the
-- file system, the call path, the assertion state) are implemented by the
-- tool that runs the design and have no body.
--
-- A TIME_RECORD counts its month from 0 (January) and its day of the
-- year from 0 (January 1).  The calendar is the proleptic Gregorian one;
-- the seconds are those of UTC, without leap seconds.
--
-- -----------------------------------------------------------------

package body ENV is

  constant DIR_SEPARATOR : STRING := "/";

  constant SECONDS_PER_DAY : INTEGER := 86_400;
  constant MICROSECONDS_PER_SECOND : INTEGER := 1_000_000;

  -- The largest integer not greater than X.
  function floor_of (X : REAL) return INTEGER is
    variable I : INTEGER := INTEGER(X);
  begin
    if REAL(I) > X then
      I := I - 1;
    end if;
    return I;
  end function floor_of;

  -- The days from 1970-01-01 to year Y, month M (1 to 12), day D: the
  -- days of the whole 400-year cycles since year 0, then of the years and
  -- days in the cycle, with the year taken to begin on March 1 so that a
  -- leap day ends it.
  function days_from_date (Y, M, D : INTEGER) return INTEGER is
    variable YEAR_FROM_MARCH : INTEGER := Y;
    variable MONTH_FROM_MARCH : INTEGER;
    variable CYCLE, YEAR_OF_CYCLE, DAY_OF_YEAR, DAY_OF_CYCLE : INTEGER;
  begin
    if M <= 2 then
      YEAR_FROM_MARCH := Y - 1;
      MONTH_FROM_MARCH := M + 9;
    else
      MONTH_FROM_MARCH := M - 3;
    end if;
    CYCLE := YEAR_FROM_MARCH / 400;
    YEAR_OF_CYCLE := YEAR_FROM_MARCH - CYCLE * 400;
    DAY_OF_YEAR := (153 * MONTH_FROM_MARCH + 2) / 5 + D - 1;
    DAY_OF_CYCLE := YEAR_OF_CYCLE * 365 + YEAR_OF_CYCLE / 4
                    - YEAR_OF_CYCLE / 100 + DAY_OF_YEAR;
    -- 719_468 days from 0000-03-01 to 1970-01-01.
    return CYCLE * 146_097 + DAY_OF_CYCLE - 719_468;
  end function days_from_date;

  -- The record of the instant DAYS days, SECS seconds and MICROS
  -- microseconds after 1970-01-01 00:00:00, with 0 <= SECS < 86_400 and
  -- 0 <= MICROS < 1_000_000.
  function record_of (DAYS, SECS, MICROS : INTEGER) return TIME_RECORD is
    variable R : TIME_RECORD;
    variable FROM_EPOCH_0 : INTEGER := DAYS + 719_468;
    variable CYCLE, DAY_OF_CYCLE, YEAR_OF_CYCLE, DAY_OF_YEAR : INTEGER;
    variable MONTH_FROM_MARCH, Y, M : INTEGER;
  begin
    CYCLE := FROM_EPOCH_0 / 146_097;
    if FROM_EPOCH_0 < 0 and CYCLE * 146_097 /= FROM_EPOCH_0 then
      CYCLE := CYCLE - 1;
    end if;
    DAY_OF_CYCLE := FROM_EPOCH_0 - CYCLE * 146_097;
    YEAR_OF_CYCLE := (DAY_OF_CYCLE - DAY_OF_CYCLE / 1_460
                      + DAY_OF_CYCLE / 36_524 - DAY_OF_CYCLE / 146_096) / 365;
    DAY_OF_YEAR := DAY_OF_CYCLE - (365 * YEAR_OF_CYCLE + YEAR_OF_CYCLE / 4
                                   - YEAR_OF_CYCLE / 100);
    MONTH_FROM_MARCH := (5 * DAY_OF_YEAR + 2) / 153;
    Y := YEAR_OF_CYCLE + CYCLE * 400;
    if MONTH_FROM_MARCH < 10 then
      M := MONTH_FROM_MARCH + 3;
    else
      M := MONTH_FROM_MARCH - 9;
      Y := Y + 1;
    end if;
    R.year := Y;
    R.month := M - 1;
    R.day := DAY_OF_YEAR - (153 * MONTH_FROM_MARCH + 2) / 5 + 1;
    R.hour := SECS / 3_600;
    R.minute := (SECS / 60) mod 60;
    R.second := SECS mod 60;
    R.microsecond := MICROS;
    -- 1970-01-01 was a Thursday.
    R.weekday := DAYOFWEEK'val((DAYS + 4) mod 7);
    R.dayofyear := DAYS - days_from_date(Y, 1, 1);
    return R;
  end function record_of;

  -- TREC advanced by DELTA seconds, to the nearest microsecond.
  function advance (TREC : TIME_RECORD; DELTA : REAL) return TIME_RECORD is
    variable WHOLE_DAYS : INTEGER := floor_of(DELTA / REAL(SECONDS_PER_DAY));
    variable REST : REAL := DELTA - REAL(WHOLE_DAYS) * REAL(SECONDS_PER_DAY);
    variable REST_SECONDS : INTEGER := floor_of(REST);
    variable DAYS : INTEGER := days_from_date(TREC.year, TREC.month + 1,
                                              TREC.day) + WHOLE_DAYS;
    variable SECS : INTEGER := TREC.hour * 3_600 + TREC.minute * 60
                               + TREC.second + REST_SECONDS;
    variable MICROS : INTEGER :=
      TREC.microsecond
      + INTEGER((REST - REAL(REST_SECONDS)) * REAL(MICROSECONDS_PER_SECOND));
  begin
    SECS := SECS + MICROS / MICROSECONDS_PER_SECOND;
    MICROS := MICROS mod MICROSECONDS_PER_SECOND;
    DAYS := DAYS + SECS / SECONDS_PER_DAY;
    SECS := SECS mod SECONDS_PER_DAY;
    return record_of(DAYS, SECS, MICROS);
  end function advance;

  function GMTIME (TIMER : REAL) return TIME_RECORD is
  begin
    return advance(record_of(0, 0, 0), TIMER);
  end function GMTIME;

  function EPOCH (TREC : TIME_RECORD) return REAL is
  begin
    return REAL(days_from_date(TREC.year, TREC.month + 1, TREC.day))
             * REAL(SECONDS_PER_DAY)
           + REAL(TREC.hour * 3_600 + TREC.minute * 60 + TREC.second)
           + REAL(TREC.microsecond) / REAL(MICROSECONDS_PER_SECOND);
  end function EPOCH;

  function "+" (TREC : TIME_RECORD; DELTA : REAL) return TIME_RECORD is
  begin
    return advance(TREC, DELTA);
  end function "+";

  function "+" (DELTA : REAL; TREC : TIME_RECORD) return TIME_RECORD is
  begin
    return advance(TREC, DELTA);
  end function "+";

  function "-" (TREC : TIME_RECORD; DELTA : REAL) return TIME_RECORD is
  begin
    return advance(TREC, -DELTA);
  end function "-";

  -- The seconds from TR2 to TR1, summed from the differences of the
  -- days, seconds and microseconds, which keeps the microseconds exact.
  function "-" (TR1, TR2 : TIME_RECORD) return REAL is
    constant DAYS : INTEGER :=
      days_from_date(TR1.year, TR1.month + 1, TR1.day)
      - days_from_date(TR2.year, TR2.month + 1, TR2.day);
    constant SECS : INTEGER :=
      (TR1.hour - TR2.hour) * 3_600 + (TR1.minute - TR2.minute) * 60
      + TR1.second - TR2.second;
  begin
    return REAL(DAYS) * REAL(SECONDS_PER_DAY) + REAL(SECS)
           + REAL(TR1.microsecond - TR2.microsecond)
             / REAL(MICROSECONDS_PER_SECOND);
  end function "-";

  function TIME_TO_SECONDS (TIME_VAL : in TIME) return REAL is
  begin
    return REAL(TIME_VAL / 1 fs) / 1.0E15;
  end function TIME_TO_SECONDS;

  function SECONDS_TO_TIME (REAL_VAL : in REAL) return TIME is
  begin
    return REAL_VAL * 1 sec;
  end function SECONDS_TO_TIME;

  -- N written with at least WIDTH digits.
  function padded (N, WIDTH : INTEGER) return STRING is
    constant IMAGE : STRING := INTEGER'image(N);
  begin
    if IMAGE'length >= WIDTH then
      return IMAGE;
    end if;
    return (1 to WIDTH - IMAGE'length => '0') & IMAGE;
  end function padded;

  -- YYYY-MM-DDTHH:MM:SS, then the first FRAC_DIGITS digits of the
  -- microseconds after a point.
  function TO_STRING (TREC : TIME_RECORD;
                      FRAC_DIGITS : INTEGER range 0 to 6 := 0)
                      return STRING is
    constant DATE_TIME : STRING :=
      padded(TREC.year, 4) & "-" & padded(TREC.month + 1, 2) & "-"
      & padded(TREC.day, 2) & "T" & padded(TREC.hour, 2) & ":"
      & padded(TREC.minute, 2) & ":" & padded(TREC.second, 2);
    constant MICROS : STRING := padded(TREC.microsecond, 6);
  begin
    if FRAC_DIGITS = 0 then
      return DATE_TIME;
    end if;
    return DATE_TIME & "." & MICROS(1 to FRAC_DIGITS);
  end function TO_STRING;

end package body ENV;
