-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/elab/clone2.vhd (nvc, GPL-3.0-or-later).
-- IDENTICAL INSTANCES that an elaborator may share (nvc clones them):
-- two component instances of one entity with the same generic map, a
-- third by direct entity instantiation, components with a TYPE generic
-- and with a port sized by two generics bound by configuration
-- specifications (`for u1, u2 : sub1 use entity work.sub1_ent;`), a
-- for generate reading one of the clones.  The upstream components sub2
-- and sub3 were bound `use open`; here they are bound to entities so
-- that their outputs are driven, and the upstream sub1_ent's constant
-- output depends on its real generic and on an `in` port.  Each check_<n>
-- port is TRUE for every input.
entity sub1_ent is
    generic ( w : integer; v : real );
    port ( d : in bit; p : out bit_vector(1 to w) );
end entity;

architecture test of sub1_ent is
begin
    proc: p <= (others => d) when v > 1.0 else (others => not d);
end architecture;

entity sub2_ent is
    generic ( type t; k : t );
    port ( p : out t );
end entity;

architecture test of sub2_ent is
begin
    p <= k;
end architecture;

entity sub3_ent is
    generic ( x, y : integer );
    port ( d : in bit_vector(3 downto 0); p : out bit_vector(x - 1 downto 0) );
end entity;

architecture test of sub3_ent is
begin
    g: for i in 0 to x - 1 generate
        p(i) <= d(i mod 4) xor bit'val(y mod 2);
    end generate;
end architecture;

entity clone2 is
    port ( d : in bit := '0';
           n : in bit_vector(3 downto 0) := "0000";
           y : out bit_vector(1 to 5);
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of clone2 is
    component sub1 is
        generic ( w : integer; v : real );
        port ( d : in bit; p : out bit_vector(1 to w) );
    end component;

    component sub2 is
        generic ( type t; k : t );
        port ( p : out t );
    end component;

    component sub3 is
        generic ( x, y : integer );
        port ( d : in bit_vector(3 downto 0); p : out bit_vector(x - 1 downto 0) );
    end component;

    signal s1, s2, s3, s6, s7 : bit_vector(1 to 5);
    signal s4 : bit_vector(3 downto 0);
    signal s5 : bit_vector(7 downto 0);
    signal i3, i4 : integer;

    for u1, u2 : sub1 use entity work.sub1_ent;
    for u3, u4 : sub2 use entity work.sub2_ent;
    for u5, u6 : sub3 use entity work.sub3_ent;
begin

    u1: component sub1
        generic map ( 5, 1.2 )
        port map ( d, s1 );

    u2: component sub1                  -- Clone of u1
        generic map ( 5, 1.2 )
        port map ( d, s2 );

    s3(4 to 5) <= "10";
    g1: for i in 1 to 3 generate        -- One copy
        p: s3(i) <= not s2(i);
    end generate;

    u3: component sub2
        generic map ( t => integer, k => 3 )
        port map ( i3 );

    u4: component sub2                  -- Clone of u3
        generic map ( t => integer, k => 3 )
        port map ( i4 );

    u5: component sub3
        generic map ( 4, 8 )
        port map ( n, s4 );

    u6: component sub3
        generic map ( 8, 4 )
        port map ( n, s5 );

    u7: entity work.sub1_ent           -- Clone of u1's entity
        generic map ( 5, 1.2 )
        port map ( d, s6 );

    u8: entity work.sub1_ent
        generic map ( 5, 0.5 )
        port map ( d, s7 );

    y <= s1;
    check_1 <= s1 = (1 to 5 => d) and s2 = s1 and s6 = s1 and s7 = not s1;
    check_2 <= s3 = ((1 to 3 => not d) & "10");
    check_3 <= i3 = 3 and i4 = 3;
    check_4 <= s4 = n and s5 = (n & n);
end architecture;
