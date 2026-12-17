-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/gentype7.vhd (nvc, GPL-3.0-or-later).
-- Generic TYPES on BLOCK statements: an integer type (`range <>`), a
-- discrete and an index type with an array type over them, and a block
-- whose generic package declares a signal of the generic array type.  The
-- constants the blocks assigned now come from `in` ports, and each
-- upstream assertion is a check_<n> port, TRUE for every input.
-- EXPECTED TO FAIL: check_2 to check_4 are not proven on read_uhdm's
-- netlist: bit_vector(s) keeps one bit, and the block's generic-package
-- array signal p.s is driven against a constant (read_uhdm defects, not
-- Surelog's).
entity gentype7 is
    port ( n  : in integer range -1000 to 1000 := 42;
           bv : in bit_vector(1 to 3) := "101";
           k  : in integer range -100 to 100 := 1;
           i_o : out integer;
           a_o : out bit_vector(1 to 3);
           v_o : out integer_vector(1 to 5);
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of gentype7 is
    signal i : integer;
    signal a : bit_vector(1 to 3);
    signal v : integer_vector(1 to 5);
begin

    b1: block is
        generic ( type t is range <> );
        generic map ( t => integer );

        signal s : t;
    begin
        i <= integer(s);
        s <= t(n);
    end block;

    b2: block is
        generic ( type e is (<>);
                  type i is range <>;
                  type t is array (i range <>) of bit );
        generic map ( e => bit, i => natural, t => bit_vector );

        signal s : t(1 to 3);
    begin
        a <= bit_vector(s);
        s <= t(bv);
    end block;

    b3: block is
        package gp is
            generic (
                type element_type is private;
                type index_type is (<>);
                type array_type is array (index_type range <>) of element_type;
                left_index, right_index : index_type );
            signal s : array_type(left_index to right_index);
        end package;

        package p is new gp
            generic map (
                element_type => integer,
                index_type => natural,
                array_type => integer_vector,
                left_index => 1,
                right_index => 5 );
    begin
        p.s <= (k, k + 1, k + 2, k + 3, k + 4);
        v <= p.s;
    end block;

    i_o <= i;
    a_o <= a;
    v_o <= v;

    check_1 <= i = n;
    check_2 <= a = bv;
    check_3 <= v(1) = k and v(5) = k + 4 and v(3) - v(2) = 1;
    -- the upstream values
    check_4 <= (i = 42 or n /= 42) and (a = "101" or bv /= "101")
               and (v = (1, 2, 3, 4, 5) or k /= 1);

end architecture;
