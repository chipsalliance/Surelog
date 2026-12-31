-- A REAL subtype keeps its name and range (#5015); a scalar subtype names
-- its base type, the one T'BASE denotes (#5016).  Every output is TRUE
-- (GHDL agrees).
entity dut is
  port (y_r, y_i, y_rl, y_rh, y_rlo, y_ft, y_fts : out boolean;
        y_b1, y_b2, y_b3, y_b4, y_b5, y_b6, y_b7, y_b8 : out boolean);
end dut;
architecture a of dut is
  subtype rs is real range 20.0 downto 0.0;
  subtype is_t is integer range 20 downto 0;
  subtype rs2 is rs range 10.0 downto 1.0;
  type ft is range -1.5 to 2.5;
  subtype fts is ft range 0.0 to 1.0;
  type i1 is range 1 to 5;
  subtype i11 is i1 range 2 to 4;
  subtype i12 is i11 range 3 to 3;
  subtype small is integer range 1 to 3;
  subtype nsub is natural range 2 to 7;
  type ph is range 0 to 1000 units fs; ps = 1000 fs; end units;
  subtype phs is ph range 1 fs to 10 fs;
  type color is (red, green, blue, white);
  subtype warm is color range green to blue;
begin
  y_r   <= rs'left = 20.0;
  y_i   <= is_t'left = 20;
  y_rl  <= rs'right = 0.0;
  y_rh  <= rs2'high = 10.0;
  y_rlo <= rs2'low = 1.0;
  y_ft  <= ft'left = -1.5;
  y_fts <= fts'base'high = 2.5;
  y_b1  <= i11'base'left = 1;
  y_b2  <= small'base'left = integer'left;
  y_b3  <= i12'base'high = 5;
  y_b4  <= nsub'base'low = integer'low;
  y_b5  <= phs'base'high = 1000 fs;
  y_b6  <= warm'base'left = red;
  y_b7  <= i11'base'right = 5;
  y_b8  <= rs2'base'right = real'right;
end a;
