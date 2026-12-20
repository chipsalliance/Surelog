-- Oracle of vhdl_top_sv_record_conv: sv_side.sv written in VHDL (the
-- structs as records), under the top of top.vhd, run under nvc.
-- nvc: golden.vhd
library ieee;
use ieee.std_logic_1164.all;

package conv_pkg is
  type req_t is record
    addr : std_logic_vector(3 downto 0);
    data : std_logic_vector(7 downto 0);
    we   : std_logic;
  end record;
  type rsp_t is record
    ok  : std_logic;
    val : std_logic_vector(7 downto 0);
  end record;
end package;

library ieee;
use ieee.std_logic_1164.all;
use work.conv_pkg.all;

entity sv_unit is
  port (req : in  req_t;
        rsp : out rsp_t);
end entity;

architecture rtl of sv_unit is
begin
  rsp.ok  <= req.we;
  rsp.val <= req.data when req.we = '1' else req.addr & not req.addr;
end architecture;

library ieee;
use ieee.std_logic_1164.all;
use work.conv_pkg.all;

entity vhdl_top_sv_record_conv_golden is
  port (addr  : in  std_logic_vector(3 downto 0) := "0000";
        data  : in  std_logic_vector(7 downto 0) := x"00";
        we    : in  std_logic := '0';
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_record_conv_golden is
  type my_req_t is record
    we   : std_logic;
    data : std_logic_vector(7 downto 0);
    addr : std_logic_vector(3 downto 0);
  end record;
  type my_rsp_t is record
    val : std_logic_vector(7 downto 0);
    ok  : std_logic;
  end record;
  signal mreq : my_req_t;
  signal mrsp : my_rsp_t;
begin
  mreq <= (we => we, data => data, addr => addr);
  u : entity work.sv_unit port map (req => req_t(mreq), my_rsp_t(rsp) => mrsp);
  check_1 <= mrsp.ok = we;
  check_2 <= mrsp.val = data when we = '1' else mrsp.val = addr & not addr;
end architecture;
