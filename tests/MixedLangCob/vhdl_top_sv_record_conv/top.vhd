-- MixedLangCob vhdl_top_sv_record_conv: a VHDL top whose own records,
-- my_req_t and my_rsp_t, list the elements of a SystemVerilog package's
-- packed structs req_t and rsp_t in another order; VHDL-2019 TYPE
-- CONVERSIONS between these CLOSELY RELATED RECORD types (LRM 9.3.6,
-- elements matched by name) are the actual of the SV module's struct input
-- (`req => req_t(mreq)`) and the formal side of its struct output
-- (`my_rsp_t(rsp) => mrsp`).  Each check_<n> port is TRUE for every input
-- value.
-- Oracle: golden.vhd, the SystemVerilog package and module written in
-- VHDL (the structs as records), run under nvc (--std=2019) with every
-- check TRUE.
-- EXPECTED TO FAIL: Surelog reports the formal conversion `my_rsp_t(rsp)
-- => mrsp` on the SV module's port as UH0701 Unsupported statement and
-- leaves rsp unconnected (Surelog #4760).
library ieee;
use ieee.std_logic_1164.all;
use work.conv_pkg.all;

entity vhdl_top_sv_record_conv is
  port (addr  : in  std_logic_vector(3 downto 0) := "0000";
        data  : in  std_logic_vector(7 downto 0) := x"00";
        we    : in  std_logic := '0';
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_record_conv is
  component sv_unit is
    port (req : in  req_t;
          rsp : out rsp_t);
  end component;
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
  u : sv_unit port map (req => req_t(mreq), my_rsp_t(rsp) => mrsp);
  check_1 <= mrsp.ok = we;
  check_2 <= mrsp.val = data when we = '1' else mrsp.val = addr & not addr;
end architecture;
