-- Vhdl2019Cob: hand-written self-checking case written from IEEE Std
-- 1076-2019 (no upstream test; LRM 6.4.2.3 / 6.4.2.4, LCS-2016-006).
-- VHDL-2019: CONDITIONAL EXPRESSIONS as the INITIAL VALUES of SIGNAL and
-- VARIABLE declarations, conditions on generics and on constants --
-- `signal s : integer := 3 when MODE = 1 else 4;` and a three-way
-- bit_vector one, a process variable `:= G * 2 when FAST else G`, a
-- variable of a function `:= x when x > 0 else -x`, and an unconstrained
-- constant whose constraint is inferred from its conditional value (and a
-- signal inferred from that constant).
-- The data comes from `in` ports; each check_<n> port is TRUE for every
-- input.
-- EXPECTED TO FAIL: check_1 is not proven on read_uhdm's netlist: the
-- process variable t, read but never written, does not take its conditional
-- initial value (uhdm2rtlil #2328).
entity lrm_cond_inits_core is
    generic ( MODE : natural := 0; FAST : boolean := false; G : natural := 5 );
    port ( x : in integer range -30 to 30;
           y : out integer;
           v : out bit_vector(3 downto 0);
           z : out integer;
           n : out natural );
end entity;

architecture rtl of lrm_cond_inits_core is
    constant K : integer := 3 when MODE = 1 else 4;
    signal s : integer := 10 when MODE = 1 else 20;
    signal sv : bit_vector(3 downto 0) := "0001" when MODE = 0 else
                                          "0010" when MODE = 1 else
                                          "0100";
    -- nvc 1.23.1 crashes on an unconstrained SIGNAL with a conditional
    -- initial value: the conditional goes on a constant, the signal takes
    -- the constant's constraint
    constant csu : bit_vector := "101" when FAST else "11110";
    signal su : bit_vector := csu;

    function mag (a : integer) return integer is
        variable r : integer := a when a > 0 else -a;
    begin
        return r;
    end function;
begin
    process (x) is
        variable t : integer := G * 2 when FAST else G;
    begin
        y <= x + t + K;
    end process;
    v <= sv;
    z <= s + mag(x);
    n <= su'length;
end architecture;

entity lrm_cond_inits is
    port ( x : in integer range -30 to 30 := -7;
           check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of lrm_cond_inits is
    signal y0, y1, z0, z1 : integer;
    signal v0, v1, v2 : bit_vector(3 downto 0);
    signal n0, n1 : natural;
    signal y2, z2 : integer;
    signal n2 : natural;
begin
    u0 : entity work.lrm_cond_inits_core
        port map (x => x, y => y0, v => v0, z => z0, n => n0);
    u1 : entity work.lrm_cond_inits_core
        generic map (MODE => 1, FAST => true, G => 6)
        port map (x => x, y => y1, v => v1, z => z1, n => n1);
    u2 : entity work.lrm_cond_inits_core
        generic map (MODE => 2)
        port map (x => x, y => y2, v => v2, z => z2, n => n2);

    check_1 <= y0 = x + 5 + 4 and y1 = x + 12 + 3 and y2 = x + 5 + 4;
    check_2 <= v0 = "0001" and v1 = "0010" and v2 = "0100";
    check_3 <= z0 = 20 + abs x and z1 = 10 + abs x and z2 = 20 + abs x;
    check_4 <= n0 = 5 and n1 = 3 and n2 = 5;
end architecture;
