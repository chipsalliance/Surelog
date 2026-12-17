-- Oracle of vhdl_top_sv_struct_port: sv_side.sv written in VHDL, under
-- the top of top.vhd, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;

package bus_pkg is
  type req_t is record
    addr : std_logic_vector(3 downto 0);
    data : std_logic_vector(7 downto 0);
    we   : std_logic;
  end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.bus_pkg.all;

entity sv_mem_if is
  port (req       : in  req_t;
        rdata     : out std_logic_vector(7 downto 0);
        last_addr : out std_logic_vector(3 downto 0));
end entity;

architecture rtl of sv_mem_if is
begin
  rdata     <= x"00" when req.we = '1' else req.addr & req.addr;
  last_addr <= req.addr xor (3 downto 0 => req.we);
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.bus_pkg.all;

entity vhdl_top_sv_struct_port_golden is
  port (addr  : in  std_logic_vector(3 downto 0) := "0000";
        data  : in  std_logic_vector(7 downto 0) := x"00";
        we    : in  std_logic := '0';
        rdata : out std_logic_vector(7 downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_struct_port_golden is
  signal req : req_t;
  signal rd  : std_logic_vector(7 downto 0);
  signal la  : std_logic_vector(3 downto 0);
begin
  req.addr <= addr;
  req.data <= data;
  req.we   <= we;
  u : entity work.sv_mem_if port map (req => req, rdata => rd, last_addr => la);
  rdata <= rd;
  check_1 <= rd = x"00" when we = '1' else rd = addr & addr;
  check_2 <= la = (addr xor (3 downto 0 => we));
end architecture;
