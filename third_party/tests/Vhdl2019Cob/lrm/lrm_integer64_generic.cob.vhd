-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 5.2.3.1, 6.5.6.2).
-- VHDL-2019: INTEGER GENERICS beyond 32 bits (INTEGER spans 64 bits): an
-- entity instantiated twice with G = 2**36 and G = 2**37 (the values
-- differ only above bit 31) and once with G = -2**40, whose port subtype
-- `integer range 0 to G / 2**30` and arithmetic depend on the generic, and
-- a generic defaulted from an earlier one (H : integer := G / 2**33).  The
-- data comes from `in` ports; each check_<n> port is TRUE for every input.
entity lrm_integer64_generic_core is
    generic ( G : integer; H : integer := G / 2**33 );
    port ( x : in integer range 0 to 1000;
           y : out integer;
           top : out integer;
           h_o : out integer );
end entity;

architecture rtl of lrm_integer64_generic_core is
begin
    y <= G + x;
    top <= G / 2**30;
    h_o <= H;
end architecture;

entity lrm_integer64_generic is
    port ( a : in integer range 0 to 1000 := 5;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_integer64_generic is
    signal y36, y37, yn, t36, t37, tn, h36, h37, hn : integer := 0;
begin
    u36 : entity work.lrm_integer64_generic_core
        generic map (G => 2**36) port map (x => a, y => y36, top => t36, h_o => h36);
    u37 : entity work.lrm_integer64_generic_core
        generic map (G => 2**37) port map (x => a, y => y37, top => t37, h_o => h37);
    un : entity work.lrm_integer64_generic_core
        generic map (G => -2**40, H => 7) port map (x => a, y => yn, top => tn, h_o => hn);

    check_1 <= y36 = 2**36 + a and y37 = 2**37 + a;
    check_2 <= y37 - y36 = 2**36 and yn = a - 2**40;
    check_3 <= t36 = 64 and t37 = 128 and tn = -1024;
    check_4 <= h36 = 8 and h37 = 16 and hn = 7;
end architecture;
