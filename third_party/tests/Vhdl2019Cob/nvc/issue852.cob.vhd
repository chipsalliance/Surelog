-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue852.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a record with UNCONSTRAINED elements (prefix : string,
-- memory : an unconstrained array of bit_vector) constrained element by
-- element by a RECORD CONSTRAINT on a function's local variable
-- (mock_completer_t(prefix(1 to prefix'length), memory(0 to
-- memory_size - 1))), and a SIGNAL of the unconstrained record type whose
-- constraints come from its initial value (init(memory_size => 8)).
-- The upstream drove two memory elements with constants after a delay;
-- here they come from `in` ports, a third port selects an element to
-- read, and check_<n> ports are TRUE for every input value.
-- EXPECTED TO FAIL: check_2 to check_4 are not proven on read_uhdm's
-- netlist: init, evaluated at compile time, declares a record local whose
-- fields its formals constrain (mc : mock_completer_t(prefix(1 to
-- prefix'length), memory(0 to memory_size - 1))), which read_uhdm's
-- evaluator refuses, so the fold is X (uhdm2rtlil #2315; sizing such
-- fields from the formals is a follow-up).
entity issue852 is
    port ( d4, d7 : in bit_vector(31 downto 0) := (others => '0');
           sel : in natural range 0 to 7 := 0;
           q : out bit_vector(31 downto 0);
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of issue852 is

    type data_array_t is array (natural range <>) of bit_vector(31 downto 0);

    type mock_completer_t is record
        -- Configuration elements
        prefix : string; -- Optional prefix used in report messages.
        -- Internal elements
        memory : data_array_t;
        -- Statistics elements
        read_count  : natural; -- Number of read transfers.
        write_count : natural; -- Number of write transfers.
    end record;

    function init (memory_size: natural; prefix: string := "apb: mock completer: ") return mock_completer_t is
        variable mc : mock_completer_t(prefix(1 to prefix'length), memory(0 to memory_size - 1));
    begin
        mc.prefix := prefix;
        mc.memory := (others => (others => '0'));
        mc.read_count := 0;
        mc.write_count := memory_size;
        return mc;
    end function;

    signal mc : mock_completer_t := init(memory_size => 8);
begin

    mc.memory(4) <= d4;
    mc.memory(7) <= d7;

    q <= mc.memory(sel);

    check_1 <= mc.memory(4) = d4 and mc.memory(7) = d7;
    check_2 <= mc.memory(0) = x"00000000" and mc.memory(5) = x"00000000"
               and mc.read_count = 0 and mc.write_count = 8;
    check_3 <= mc.prefix = "apb: mock completer: " and mc.prefix'length = 21
               and mc.memory'length = 8;
    check_4 <= q = d4 when sel = 4 else
               q = d7 when sel = 7 else
               q = x"00000000";

end architecture;
