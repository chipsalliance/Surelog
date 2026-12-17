-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue1393.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an EMPTY record type (`type r4 is record end record`), next
-- to records whose elements are constrained in the type, by a subtype, by
-- another element's range ('range of a subtype), or left unconstrained
-- and constrained at the object.  The upstream case reported each
-- object's 'image; here the objects are driven from `in` ports and
-- check_<n> ports compare what each element holds, TRUE for every input.
-- EXPECTED TO FAIL: check_2 is not proven on read_uhdm's netlist: an empty
-- record's signals become 1-bit undriven wires (a read_uhdm defect, not
-- Surelog's).
entity issue1393 is
    port ( x : in bit_vector(3 downto 0) := "0000";
           z : in bit_vector(1 downto 0) := "00";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture a of issue1393 is
    signal s0 : bit_vector(3 downto 0);

    subtype t1 is bit_vector(3 downto 0);
    signal s1 : t1;

    type r2 is record
        d : bit_vector(3 downto 0);
    end record;
    signal s2 : r2;

    type r3 is record
        d : t1;
    end record;
    signal s3 : r3;

    type r4 is record
    end record;
    signal s4, s4b : r4;

    type r5 is record
        d : bit_vector;
    end record;
    signal s5 : r5(d(3 downto 0));

    type r6 is record
        d : bit_vector;
        d2 : bit_vector(3 downto 0);
    end record;
    signal s6 : r6(d(3 downto 0));

    type r7 is record
        d : bit_vector(t1'range);
    end record;
    signal s7 : r7;

    type r8 is record
        d : bit_vector(3 downto 0);
        d2 : bit_vector(3 downto 0);
    end record;
    signal s8 : r8;

    type r9 is record
        d : bit_vector(3 downto 0);
        d2 : bit_vector;
    end record;
    signal s9 : r9(d2(1 downto 0));

    type r10 is record
        d : bit_vector(1 downto 0);
        d2 : bit_vector(1 downto 0);
        d3 : bit_vector(1 downto 0);
        d4 : bit_vector(1 downto 0);
        d5 : bit_vector(1 downto 0);
        d6 : bit_vector(1 downto 1);
    end record;
    signal s10 : r10;

begin
    s0 <= x;
    s1 <= not x;
    s2.d <= x;
    s3.d <= x xor "1010";
    s5.d <= x;
    s6 <= (d => x, d2 => not x);
    s7.d <= x;
    s8 <= (x, x(1 downto 0) & x(3 downto 2));
    s9 <= (d => x, d2 => z);
    s10 <= (z, not z, x(3 downto 2), x(1 downto 0), z xor x(1 downto 0), d6 => z(1 downto 1));

    check_1 <= s0 = x and s1 = not x and s2.d = x and s3.d = (x xor "1010");
    -- two objects of the empty record type are equal
    check_2 <= s4 = s4b;
    check_3 <= s5.d = x and s6.d = x and s6.d2 = not x and s7.d = x
               and s8.d = x and s8.d2 = x(1 downto 0) & x(3 downto 2);
    check_4 <= s9.d = x and s9.d2 = z
               and s10.d = z and s10.d2 = not z and s10.d3 = x(3 downto 2)
               and s10.d4 = x(1 downto 0) and s10.d5 = (z xor x(1 downto 0))
               and s10.d6(1) = z(1);
end architecture;
