-- MixedLangCob vhdl_top_sv_struct_port: a VHDL top using a SystemVerilog
-- package's packed struct type for a signal whose fields it drives, and
-- connecting that signal to a SystemVerilog module's struct port.  Each
-- check_<n> port is TRUE for every input value.
-- Oracle: golden.vhd, the SystemVerilog package and module written in
-- VHDL (the struct as a record), run under nvc (--std=2019) with every
-- check TRUE.
-- EXPECTED TO FAIL: Surelog reports UH0705 on `signal req : req_t`, a
-- VHDL object typed by a SystemVerilog package typedef (#4629).
library ieee;
use ieee.std_logic_1164.all;
use work.bus_pkg.all;

entity vhdl_top_sv_struct_port is
  port (addr  : in  std_logic_vector(3 downto 0) := "0000";
        data  : in  std_logic_vector(7 downto 0) := x"00";
        we    : in  std_logic := '0';
        rdata : out std_logic_vector(7 downto 0);
        check_1, check_2 : out boolean);
end entity;

architecture rtl of vhdl_top_sv_struct_port is
  component sv_mem_if is
    port (req       : in  req_t;
          rdata     : out std_logic_vector(7 downto 0);
          last_addr : out std_logic_vector(3 downto 0));
  end component;
  signal req : req_t;
  signal rd  : std_logic_vector(7 downto 0);
  signal la  : std_logic_vector(3 downto 0);
begin
  req.addr <= addr;
  req.data <= data;
  req.we   <= we;
  u : sv_mem_if port map (req => req, rdata => rd, last_addr => la);
  rdata <= rd;
  check_1 <= rd = x"00" when we = '1' else rd = addr & addr;
  check_2 <= la = (addr xor (3 downto 0 => we));
end architecture;
