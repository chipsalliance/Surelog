-- An entity port of an unconstrained array of records, a plain `in` port
-- or an array mode view, associated with a slice s(2 to 3): the port has
-- the slice's index range, so a generate over p'range is elaborated
-- (#4758).  Every check is TRUE.
package pd3 is
    type r_t is record
        a : bit;
        b : bit;
    end record;
    type r_arr is array (natural range <>) of r_t;
    view v of r_t is
        a : in;
        b : in;
    end view;
end package;
use work.pd3.all;
entity cord3 is
    port ( p : in r_arr; o : out bit_vector );
end entity;
architecture rtl of cord3 is
begin
    g : for i in p'range generate
        o(i) <= p(i).a xor p(i).b;
    end generate;
end architecture;
use work.pd3.all;
entity cord4 is
    port ( p : view (v) of r_arr; o : out bit_vector );
end entity;
architecture rtl of cord4 is
begin
    g : for i in p'range generate
        o(i) <= p(i).a xor p(i).b;
    end generate;
end architecture;
use work.pd3.all;
entity topd3 is
    port ( x : in bit_vector(0 to 3);
           check_1, check_2 : out boolean );
end entity;
architecture a of topd3 is
    signal s : r_arr(0 to 3);
    signal y : bit_vector(2 to 3);
    signal z : bit_vector(0 to 2);
begin
    g : for i in 0 to 3 generate
        s(i) <= (x(i), x(3 - i));
    end generate;
    u : entity work.cord3 port map (p => s(2 to 3), o => y);
    w : entity work.cord4 port map (p => s(0 to 2), o => z);
    check_1 <= y(2) = (x(2) xor x(1)) and y(3) = (x(3) xor x(0));
    check_2 <= z(0) = (x(0) xor x(3)) and z(1) = (x(1) xor x(2)) and z(2) = (x(2) xor x(1));
end architecture;
