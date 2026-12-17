-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/issue854.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: mode views on BLOCK ports -- `port (p : view t_rec2_view)`
-- and `port (p : view t_rec2_view'converse)` -- with a record element
-- (b : t_rec1) taking the mode of the view.  The signals the test drove
-- are `in` ports and each upstream assertion is a check_<n> port that is
-- TRUE for every input value.
entity issue854 is
    port ( a1 : in natural range 0 to 1023 := 1;
           f2 : in natural range 0 to 1023 := 5;
           s1_o, s2_o : out natural;
           check_1, check_2, check_3 : out boolean );
end entity;

architecture test of issue854 is
    type t_rec1 is record
        f : natural;
    end record;

    type t_rec2 is record
        a : natural;
        b : t_rec1;
    end record;

    view t_rec2_view of t_rec2 is
        a : in;
        b : out;
    end view;

    signal s1, s2 : t_rec2;
begin

    s1.a <= a1;
    s2.b.f <= f2;

    b1: block is
        port ( p : view t_rec2_view);
        port map ( s1 );
    begin
        p.b.f <= p.a + 1;
    end block;

    b2: block is
        port ( p : view t_rec2_view'converse);
        port map ( s2 );
    begin
        p.a <= p.b.f * 2;
    end block;

    s1_o <= s1.b.f;
    s2_o <= s2.a;

    check_1 <= s1.b.f = a1 + 1;
    check_2 <= s2.a = f2 * 2;
    -- the upstream values: s1.b.f = 2 and s2.a = 10 after s1.a <= 1 and
    -- s2.b.f <= 5
    check_3 <= s1.b.f = 2 and s2.a = 10 when a1 = 1 and f2 = 5 else true;

end architecture;
