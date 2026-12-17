-- Oracle of sv_top_vhdl_function_width: top.sv written in VHDL, run under
-- nvc.
-- nvc: enc_pkg.vhd golden.vhd
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity sv_top_vhdl_function_width_golden is
  port (req : in std_logic_vector(15 downto 0) := x"0000";
        idx16 : out std_logic_vector(3 downto 0);
        check_1, check_2, check_3 : out boolean);
end entity;

architecture rtl of sv_top_vhdl_function_width_golden is
  signal i8, i5 : std_logic_vector(2 downto 0);
  signal i16 : std_logic_vector(3 downto 0);
  signal v8, v5, v16 : std_logic;
  function top_bit (r : std_logic_vector(15 downto 0); n : natural) return std_logic_vector is
    variable t : std_logic_vector(4 downto 0) := (others => '0');
  begin
    for i in 0 to n - 1 loop
      if r(i) = '1' then
        t := '1' & std_logic_vector(to_unsigned(i, 4));
      end if;
    end loop;
    return t;
  end function;
begin
  u8 : entity work.prio_enc generic map (N => 8) port map (req(7 downto 0), i8, v8);
  u5 : entity work.prio_enc generic map (N => 5) port map (req(4 downto 0), i5, v5);
  u16 : entity work.prio_enc generic map (N => 16) port map (req, i16, v16);
  idx16 <= i16;
  check_1 <= v8 & '0' & i8 = top_bit(req, 8);
  check_2 <= v5 & '0' & i5 = top_bit(req, 5);
  check_3 <= v16 & i16 = top_bit(req, 16);
end architecture;
