-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/elab/issue1017.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-059): an entity whose generic type is an ARRAY of an
-- unspecified element type -- `type t is array (natural range <>) of type
-- is private` -- and which declares a two-dimensional array of t'element
-- and ports of t'element.  Instantiated with integer_vector and with
-- bit_vector; the data comes from `in` ports, and each check_<n> port is
-- TRUE for every input.
-- EXPECTED TO FAIL: check_1 and check_2 are not proven on read_uhdm's
-- netlist: the integer_vector top-level port reads reversed in the
-- sub-entity (uhdm2rtlil #2221).
entity sub is
    generic (type t is array (natural range <>) of type is private);
    port ( d : in t(0 to 3);
           y : out t'element;
           z : out t(0 to 1) );
end entity;

architecture test of sub is
    type data_array is array (natural range <>, natural range <>) of t'element;
    signal data : data_array(1 to 2, 2 to 3);
begin
    data(1, 2) <= d(0);
    data(1, 3) <= d(1);
    data(2, 2) <= d(2);
    data(2, 3) <= d(3);
    y <= data(2, 3);
    z <= (data(1, 2), data(2, 2));
end architecture;

-------------------------------------------------------------------------------

entity issue1017 is
  port ( di : in integer_vector(0 to 3) := (0, 0, 0, 0);
         db : in bit_vector(0 to 3) := "0000";
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of issue1017 is
    signal yi : integer;
    signal zi : integer_vector(0 to 1);
    signal yb : bit;
    signal zb : bit_vector(0 to 1);
begin
    u: entity work.sub generic map (integer_vector)
        port map (d => di, y => yi, z => zi);
    v: entity work.sub generic map (t => bit_vector)
        port map (d => db, y => yb, z => zb);
    check_1 <= yi = di(3);
    check_2 <= zi = (di(0), di(2));
    check_3 <= yb = db(3);
    check_4 <= zb = db(0) & db(2);
end architecture;
