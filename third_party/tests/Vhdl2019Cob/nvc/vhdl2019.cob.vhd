-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/vhdl2019.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-086): an interface list whose declarations refer to
-- the EARLIER DECLARATIONS OF THE SAME LIST -- a generic defaulted from an
-- earlier generic (G2 := G1), a generic declared G6'SUBTYPE, a port
-- constrained by an earlier port (P2 : bit_vector(P1'RANGE)) and a port
-- declared P1'SUBTYPE -- with the regularized endings of LCS-2016-055a
-- (`end ;` after a component) and an interface list's trailing semicolon
-- (LCS-2016-071a).  The entity, empty upstream, and its STRING ports are a
-- bit_vector reducer here; it is instantiated with defaulted and with
-- mapped generics, the data comes from `in` ports, and each check_<n>
-- port is TRUE for every input.
package pack055a is
    component E is
        generic (G1 : integer; G2 : integer := G1; G3, G4, G5, G6 : integer;
                 G7 : G6'subtype := 3;);
        port (P1 : in bit_vector(G3 to G4); P2 : in bit_vector(P1'range);
              P3 : in P1'subtype; Y : out integer; Z : out bit_vector(P1'range););
    end ;
end package ;

entity E is
    generic (G1 : integer; G2 : integer := G1; G3, G4, G5, G6 : integer;
             G7 : G6'subtype := 3;);
    port (P1 : in bit_vector(G3 to G4); P2 : in bit_vector(P1'range);
          P3 : in P1'subtype; Y : out integer; Z : out bit_vector(P1'range););
end E;

architecture test of E is
begin
    Z <= P1 xor P2 xor P3;
    Y <= G1 * 1000 + G2 * 100 + G5 * 10 + G7 + P1'length;
end architecture;

use work.pack055a.all;

entity vhdl2019 is
    port ( a : in bit_vector(3 downto 0) := "0000";
           b : in bit_vector(3 downto 0) := "0000";
           c : in bit_vector(3 downto 0) := "0000";
           z1, z2 : out bit_vector(3 downto 0);
           check_1, check_2, check_3, check_4 : out boolean; );
end entity;

architecture test of vhdl2019 is
    signal y1, y2 : integer;
    signal z1_i, z2_i : bit_vector(1 to 4);
begin
    u1 : entity work.E
        generic map (G1 => 2, G3 => 1, G4 => 4, G5 => 5, G6 => 6)
        port map (P1 => a, P2 => b, P3 => c, Y => y1, Z => z1_i);

    u2 : component E
        generic map (G1 => 1, G2 => 4, G3 => 1, G4 => 4, G5 => 0, G6 => 0,
                     G7 => 9)
        port map (P1 => a, P2 => b, P3 => b, Y => y2, Z => z2_i);

    z1 <= z1_i;
    z2 <= z2_i;
    check_1 <= y1 = 2000 + 200 + 50 + 3 + 4;
    check_2 <= y2 = 1000 + 400 + 0 + 9 + 4;
    check_3 <= z1_i = (a xor b xor c);
    check_4 <= z2_i = a;
end architecture;
