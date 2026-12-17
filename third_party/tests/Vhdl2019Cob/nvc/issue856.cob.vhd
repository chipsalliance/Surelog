-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue856.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a mode view as the mode of a procedure's SIGNAL formal
-- (`signal s : view t_rec_out`, the 'converse alias), and an array mode
-- view on a block port associated element by element (p(1) => s) whose
-- elements a for-generate inside the block walks.  The values the
-- procedure wrote are offset by an `in` port, and each upstream
-- assertion is a check_<n> port that is TRUE for every input value.
-- EXPECTED TO FAIL: the checks are not proven on read_uhdm's netlist,
-- because of a read_uhdm defect (p(i).f(j).x through the array-view block port does not
-- resolve).
entity issue856 is
    port ( k : in natural range 0 to 15 := 0;
           g_o : out natural;
           check_1, check_2 : out boolean );
end entity;

architecture test of issue856 is
    type t_point is record
        x, y : natural;
    end record;

    type t_point_array is array (natural range <>) of t_point;

    type t_rec is record
        f : t_point_array(1 to 3);
        g : natural;
    end record;

    view t_rec_in of t_rec is
        f : in;
        g : out;
    end view;

    alias t_rec_out is t_rec_in'converse;

    type t_rec_array is array (natural range <>) of t_rec;

    procedure do_write (signal s : view t_rec_out; k : natural) is
    begin
        for i in s.f'range loop
            s.f(i) <= (i*2 + k, i*2 + 1);
        end loop;
    end procedure;

    signal s : t_rec;
begin

    p1: process (k) is
    begin
        do_write(s, k);
    end process;

    b: block is
        port ( p : view (t_rec_in) of t_rec_array );
        port map ( p(1) => s );
    begin

        g: for i in p'range generate
            p2: process (all)
                variable sum : integer;
            begin
                sum := 0;
                for j in p(i).f'range loop
                    sum := sum + p(i).f(j).x + p(i).f(j).y;
                end loop;
                p(i).g <= sum;
            end process;
        end generate;

    end block;

    g_o <= s.g;
    -- (2+k + 3) + (4+k + 5) + (6+k + 7)
    check_1 <= s.g = 27 + 3 * k;
    -- the upstream value
    check_2 <= s.g = 27 when k = 0 else true;

end architecture;
