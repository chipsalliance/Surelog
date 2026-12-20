-- std.env's tool-information functions (VHDL-2019 16.5.7) under -synth
-- (chipsalliance/Surelog#4739): each returns the value of the conditional
-- analysis identifier of the same name (24.2), a string constant here.
-- Called by a simple name (std.env used) and by an expanded name, and
-- through 'length.  The .sl sets TOOL_VENDOR with -vhdlcond: the function
-- returns that value (vendor_len = 4).
use std.env.all;
entity dut is
  port (check_1, check_2, check_3, check_4 : out boolean;
        vendor_len : out natural);
end entity;
architecture a of dut is
begin
  check_1 <= std.env.vhdl_version = "2019" and vhdl_version = "2019";
  check_2 <= std.env.tool_type = "SIMULATION" or tool_type = "SYNTHESIS";
  check_3 <= std.env.tool_name'length > 0 and tool_version'length > 0;
  check_4 <= tool_edition'length >= 0;
  vendor_len <= tool_vendor'length;
end architecture;
