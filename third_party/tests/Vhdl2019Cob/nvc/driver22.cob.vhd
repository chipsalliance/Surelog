-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/driver22.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: a BLOCK port of mode view over an ARRAY of records
-- (view (t_rec_in) of t_rec_array) associated element by element
-- (p(0) => s, p(1) => t), each element's `out` field written from its
-- `in` field.  Upstream, a process wrote p(sel).g with a variable index,
-- which drives the whole port, its `in` fields too (an error); here a for
-- generate writes p(i).g with a static index.  The `in` fields come from
-- `in` ports, and each check_<n> port is TRUE for every input.
entity driver22 is
  port ( f0, f1 : in natural range 0 to 1000 := 0;
         g0_o, g1_o : out integer;
         check_1, check_2 : out boolean );
end entity;

architecture test of driver22 is
    type t_rec is record
        f, g : integer;
    end record;

    type t_rec_array is array (natural range <>) of t_rec;

    view t_rec_in of t_rec is
        f : in;
        g : out;
    end view;

    signal s, t : t_rec;
begin
    s.f <= f0;
    t.f <= f1;
    b: block is
        port ( p : view (t_rec_in) of t_rec_array );
        port map ( p(0) => s, p(1) => t );
    begin
        g: for i in 0 to 1 generate
            p(i).g <= p(i).f + 1 + i;
        end generate;
    end block;
    g0_o <= s.g;
    g1_o <= t.g;
    check_1 <= s.g = f0 + 1;
    check_2 <= t.g = f1 + 2;
end architecture;
