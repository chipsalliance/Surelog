-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/sem/issue232.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019: an INDIVIDUAL ASSOCIATION OF STRING PORTS, some of whose
-- subelements are associated with OPEN (`b(1) => b(1), b(2) => open`, which
-- VHDL-2008 forbids and VHDL-2019 allows), next to a whole input left open
-- that takes its default ("AB").  The upstream observed nothing; here the
-- pieces come from `in` ports and each check_<n> port is TRUE when the
-- pieces land where the association puts them.
entity issue232_sub is
    port (
        a   :   in  string(1 to 2) := "AB";
        b   :   out string(1 to 2));
end entity issue232_sub;

architecture test of issue232_sub is
begin
    b(1) <= a(1);
    b(2) <= a(2);
end architecture test;

entity issue232 is
    port (
        x, y    : in  character;
        check_1 : out boolean;
        check_2 : out boolean;
        check_3 : out boolean);
end entity issue232;

architecture test of issue232 is
    signal b : string(1 to 2);
    signal c : string(1 to 2);
    signal d : string(1 to 2);
begin
e1: entity work.issue232_sub
    port map (
        a      => open,
        b(1)   => b(1),
        b(2)   => open
    );
    -- The pieces in the other order than the formal's.
e2: entity work.issue232_sub
    port map (
        a(2)   => x,
        a(1)   => y,
        b(1)   => c(1),
        b(2)   => c(2)
    );
e3: entity work.issue232_sub
    port map (
        a(1)   => x,
        a(2)   => 'q',
        b(2)   => d(2),
        b(1)   => open
    );
    b(2) <= 'B';
    d(1) <= x;
    check_1 <= b = "AB";
    check_2 <= c(1) = y and c(2) = x;
    check_3 <= d = (x, 'q');
end architecture test;
