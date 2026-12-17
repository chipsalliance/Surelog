-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/elab/issue1201.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-059): an entity with a generic type DATA_TYPE and a
-- generic ARRAY type of it -- `type DATA_ARRAY_TYPE is array (natural range
-- <>) of data_type` -- mapped to a byte subtype and a constrained array of
-- bytes, and its array port associated in pieces (`input(0) =>`,
-- `input(1 to 2) =>`).  The entity, empty upstream, is a priority
-- multiplexer here; the selector and the data come from `in` ports, and
-- each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist: the
-- array port associated in pieces reads its actual reversed (uhdm2rtlil
-- #2221).
entity Foo is
    generic (
        type DATA_TYPE;
        type DATA_ARRAY_TYPE is array (natural range <>) of data_type;
        INPUTS : positive);
    port (
        selector : in bit_vector(INPUTS-1 downto 0);
        input : in data_array_type(0 to INPUTS-1);
        output : out data_type);
end entity;

architecture rtl of Foo is
begin
    process (selector, input) is
    begin
        output <= input(0);
        for i in INPUTS - 1 downto 0 loop
            if selector(i) = '1' then
                output <= input(i);
            end if;
        end loop;
    end process;
end architecture;

-------------------------------------------------------------------------------

entity issue1201 is
  port ( sel : in bit_vector(2 downto 0) := "000";
         in0, in1, in2 : in bit_vector(7 downto 0) := x"00";
         y_o : out bit_vector(7 downto 0);
         check_1, check_2 : out boolean );
end entity;

architecture rtl of issue1201 is

    constant INPUTS : positive := 3;

    subtype data_type_1 is bit_vector(7 downto 0);
    type data_array_type_1 is array (0 to INPUTS - 1) of data_type_1;

    signal input : data_array_type_1;
    signal output : data_type_1;

begin

    input <= (in0, in1, in2);

    foo_inst : entity work.Foo
        generic map (
            DATA_TYPE => data_type_1,
            DATA_ARRAY_TYPE => data_array_type_1,
            INPUTS => INPUTS)
        port map (
            selector => sel,
            input(0) => input(0),
            input(1 to 2) => input(1 to 2),
            output => output);

    y_o <= output;
    check_1 <= output = in0 when sel(0) = '1' or sel = "000" else
               output = in1 when sel(1) = '1' else
               output = in2;
    check_2 <= (output = in2) when sel = "100" else true;

end architecture;
