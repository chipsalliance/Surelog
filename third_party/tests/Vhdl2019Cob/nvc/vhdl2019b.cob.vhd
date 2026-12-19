-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/vhdl2019.vhd (nvc, GPL-3.0-or-later; vhdl2019b here, the
-- parts the variant vhdl2019 leaves out).
-- VHDL-2019: a SUBPROGRAM interface list whose formal is declared by the
-- subtype of an earlier formal of the same list (LCS-2016-086: `Y4 :
-- Y1'subtype`), the procedure and a function declared with their bodies
-- in an ENTITY's declarative part and called from its architecture, and
-- the tool-information functions of STD.ENV (LCS-2016-006f: VHDL_VERSION,
-- TOOL_TYPE, TOOL_NAME).  (The upstream's `Y3 : integer range Y1 to Y2` is
-- dropped: nvc 1.23.1 crashes on a call of a subprogram with such a
-- formal.)  The upstream procedure had no body and the package only
-- reported the strings; here the procedure and a function clamp and sum
-- values from `in` ports, the strings are compared with what any tool
-- returns (VHDL_VERSION is "2019"; TOOL_TYPE is SIMULATION or SYNTHESIS),
-- and each check_<n> port is TRUE for every input.
-- EXPECTED TO FAIL: check_4 is not proven on read_uhdm's netlist: the
-- STD.ENV tool-information functions are left unbound (Surelog #4739).
entity vhdl2019b is
  generic ( LO : integer := -4; HI : integer := 11 );
  port ( a : in integer range -8 to 15 := 0;
         b : in integer range -8 to 15 := 0;
         y : out integer;
         check_1, check_2, check_3, check_4 : out boolean );

  procedure X (Y1, Y2 : integer; Y3 : integer; Y4 : Y1'subtype;
               variable r : out integer) is
  begin
    r := Y3 + Y4 - Y1;
  end procedure;

  function clamp (lo, hi : integer; v : integer; w : integer)
    return integer is
  begin
    if v + w < lo then
      return lo;
    elsif v + w > hi then
      return hi;
    else
      return v + w;
    end if;
  end function;

end entity;

architecture test of vhdl2019b is
  impure function env_ok return boolean is
  begin
    return std.env.vhdl_version = "2019"
           and (std.env.tool_type = "SIMULATION"
                or std.env.tool_type = "SYNTHESIS")
           and std.env.tool_name'length > 0;
  end function;

  signal r : integer;
begin
  process (a, b) is
    variable v : integer;
  begin
    X(LO, HI, clamp(LO, HI, a, 0), b, v);
    r <= v;
  end process;

  y <= r;
  check_1 <= r = clamp(LO, HI, a, 0) + b - LO;
  check_2 <= clamp(LO, HI, a, b) >= LO and clamp(LO, HI, a, b) <= HI;
  check_3 <= clamp(LO, HI, a, b) = a + b or a + b < LO or a + b > HI;
  check_4 <= env_ok;
end architecture;
