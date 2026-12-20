-- A block's port of a mode view whose elements go both ways, bound to an
-- element of an array of records (q => s(i)): each element is connected in
-- the direction the view gives it (#4757).  Every check is TRUE.
package pc is
    type r_t is record
        a : bit;
        o : bit;
    end record;
    type r_arr is array (natural range <>) of r_t;
    view v of r_t is
        a : in;
        o : out;
    end view;
end package;
use work.pc.all;
entity topc is
    port ( x : in bit_vector(0 to 1);
           check_1 : out boolean );
end entity;
architecture a of topc is
    signal s : r_arr(0 to 1);
begin
    g : for i in 0 to 1 generate
        b : block
            port ( q : view v'converse of r_t );
            port map ( q => s(i) );
        begin
            q.a <= x(i);
        end block;
        s(i).o <= not s(i).a;
    end generate;
    check_1 <= s(0).o = not x(0) and s(1).o = not x(1);
end architecture;
