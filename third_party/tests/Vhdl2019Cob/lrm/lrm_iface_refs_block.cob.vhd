-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LCS-2016-086, LRM 6.5.6).
-- VHDL-2019: interface lists that refer to their EARLIER DECLARATIONS, in a
-- BLOCK header (`generic (G1 : natural; G2 : G1'subtype := G1 + 1)`,
-- `bq : out bp'subtype`) and in a COMPONENT declaration (`G2 : natural :=
-- G1 * 2`, an unconstrained `p : in bit_vector` and `q : out p'subtype`)
-- bound by default to an entity declared the same way, the component
-- instantiated with G2 defaulted and set.  The data comes from `in` ports;
-- each check_<n> port is TRUE for every input.
entity cmp_refs is
    generic ( G1 : natural; G2 : natural := G1 * 2 );
    port ( p : in bit_vector; q : out p'subtype; n : out natural );
end entity;

architecture rtl of cmp_refs is
begin
    q <= p rol 1;
    n <= G1 + G2 + p'length;
end architecture;

entity lrm_iface_refs_block is
    port ( a : in bit_vector(3 downto 0) := "0011";
           b : in bit_vector(0 to 5) := "100110";
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_iface_refs_block is
    component cmp_refs is
        generic ( G1 : natural; G2 : natural := G1 * 2 );
        port ( p : in bit_vector; q : out p'subtype; n : out natural );
    end component;
    signal q1 : bit_vector(3 downto 0);
    signal n1, n2, n3 : natural;
    signal q2 : bit_vector(0 to 5);
    signal q3 : bit_vector(3 downto 0);
begin
    blk : block
        generic ( G1 : natural; G2 : G1'subtype := G1 + 1 );
        generic map ( G1 => 3 );
        port ( bp : in bit_vector(3 downto 0); bq : out bp'subtype;
               bn : out natural );
        port map ( bp => a, bq => q1, bn => n1 );
    begin
        bq <= not bp;
        bn <= G1 * 10 + G2;
    end block blk;

    u1 : cmp_refs generic map (G1 => 5) port map (p => b, q => q2, n => n2);
    u2 : cmp_refs generic map (G1 => 1, G2 => 7)
        port map (p => a, q => q3, n => n3);

    check_1 <= q1 = not a and n1 = 34;
    check_2 <= q2 = (b rol 1) and n2 = 5 + 10 + 6;
    check_3 <= q3 = (a rol 1) and n3 = 1 + 7 + 4;
    check_4 <= q2'length = 6 and q3'left = 3;
end architecture;
