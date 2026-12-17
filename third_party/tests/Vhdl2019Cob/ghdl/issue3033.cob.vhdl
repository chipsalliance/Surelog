-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3033/ranges.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019: a CONDITIONAL RETURN STATEMENT with no else
-- (`return true when str(i) = find;` inside a loop), the 64-bit
-- INTEGER of VHDL-2019 (integer'low / 'high, natural'high,
-- positive'high, a user int64 type) and a physical type whose range is
-- natural's.  The upstream asserted on constants and searched a string
-- for a character; here the search runs over an `in` port too, and each
-- upstream assertion is a check_<n> port that is TRUE for every input
-- value.
-- EXPECTED TO FAIL: check_1 and check_4 are not proven on read_uhdm's
-- netlist: a loop over 'range of an unconstrained bit_vector formal does
-- not run (uhdm2rtlil #2213); a physical literal carries its abstract
-- literal, not its value in the primary unit (Surelog #4665), and
-- freq'image(5 Hz) is not evaluated (uhdm2rtlil #2190).
entity issue3033 is
    port ( s : in bit_vector(7 downto 0) := x"00";
           f : in bit := '0';
           n : in integer range -1000 to 1000 := 0;
           found : out boolean;
           check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of issue3033 is
    type int64 is range -9223372036854775807 - 1 to 9223372036854775807;

    type freq is range natural'low to natural'high units
        Hz;
        kHz = 1000 Hz;
        MHz = 1000 kHz;
        GHz = 1000 MHz;
        THz = 1000 GHz;
    end units;

    function contains(str : string; find : character) return boolean is
    begin
        for i in str'range loop
            return true when str(i) = find;
        end loop;
        return false;
    end function;

    function contains(str : bit_vector; find : bit) return boolean is
    begin
        for i in str'range loop
            return true when str(i) = find;
        end loop;
        return false;
    end function;

    -- the position of the first (leftmost) bit equal to find, else -1
    function first(str : bit_vector; find : bit) return integer is
    begin
        for i in str'range loop
            return i when str(i) = find;
        end loop;
        return -1;
    end function;

    constant freq_5Hz : string := freq'image(5 Hz);
    signal n64 : int64;
begin

    n64 <= int64(n) * 4000000000;
    found <= contains(s, f);

    check_1 <= contains(s, f) = ((f = '1' and s /= x"00") or
                                (f = '0' and s /= x"ff"));
    check_2 <= (first(s, f) = -1) = not contains(s, f) and
               (first(s, f) = -1 or s(first(s, f)) = f);
    check_3 <= integer'low <= -9223372036854775807 - 1 and
               integer'high >= 9223372036854775807 and
               natural'low = 0 and natural'high >= 9223372036854775807 and
               positive'low = 1 and positive'high >= 9223372036854775807 and
               int64'low <= -9223372036854775807 - 1 and
               int64'high >= 9223372036854775807;
    check_4 <= freq'low = 0 Hz and freq'high = 9223372036854775807 Hz and
               1 THz = 1000000000000 Hz and
               not contains(freq_5Hz, '.') and contains("5.0", '.');
    -- a product past 32 bits in the 64-bit integer
    check_5 <= integer(n64 / 4000000000) = n and
               (n64 > 2 ** 32) = (n > 1);

end architecture;
