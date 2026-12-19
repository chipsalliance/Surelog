-- Vhdl2019Cob: hand-written self-checking variant of
-- nvc test/parse/interface.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LCS-2016-045a): a MODE VIEW declared in a PACKAGE, over a
-- record with an unconstrained STRING element and a NULL-RANGE element
-- (`d : bit_vector(0 to -1)`, mode inout), and the package's ALIAS of its
-- converse (`alias slave is master'converse`).  Entity ports use the view
-- and the alias, through a use clause, with the string element constrained
-- in the port (`view master of rec_t(b(1 to 4))`).  The upstream
-- package was only parsed; here one instance (the master side) turns a
-- into the string b and the vector c, the other (the slave side) drives a
-- from an `in` port and reads b and c back, and each check_<n> port is
-- TRUE for every input.
-- EXPECTED TO FAIL: check_2 and check_4 are not proven on read_uhdm's
-- netlist: an element select of the record's string element (r.b(2),
-- p.b(1)) reads 0 (uhdm2rtlil #2311).
package pack045c is
  type rec_t is record
    a : natural;
    b : string;
    c : bit_vector(7 downto 0);
    d : bit_vector(0 to -1);
  end record;

  view master of rec_t is
    a : in;
    b : out;
    c : out;
    d : inout;
  end view;

  alias slave is master'converse;
end package;

library ieee;
use ieee.numeric_bit.all;
use work.pack045c.all;

entity iface_master is
  port ( p : view master of rec_t(b(1 to 4)) );
end entity;

architecture rtl of iface_master is
  function letter (n : natural) return character is
  begin
    return character'val(character'pos('A') + n mod 26);
  end function;
begin
  p.b <= letter(p.a) & letter(p.a + 1) & '-' & letter(p.a / 26);
  p.c <= bit_vector(to_unsigned(p.a mod 256, 8)) xor x"5a";
end architecture;

use work.pack045c.all;

entity iface_slave is
  port ( p : view slave of rec_t(b(1 to 4));
         n : in natural range 0 to 255;
         first : out character;
         c : out bit_vector(7 downto 0) );
end entity;

architecture rtl of iface_slave is
begin
  p.a <= n;
  first <= p.b(1);
  c <= p.c;
end architecture;

library ieee;
use ieee.numeric_bit.all;
use work.pack045c.all;

entity interface is
  port ( n : in natural range 0 to 255 := 0;
         c : out bit_vector(7 downto 0);
         check_1, check_2, check_3, check_4 : out boolean );
end entity;

architecture test of interface is
  signal r : rec_t(b(1 to 4));
  signal first : character;
  signal cs : bit_vector(7 downto 0);
begin
  um: entity work.iface_master port map (p => r);
  us: entity work.iface_slave port map (p => r, n => n, first => first, c => cs);

  c <= cs;
  check_1 <= r.a = n;
  check_2 <= first = character'val(65 + n mod 26) and r.b(3) = '-';
  check_3 <= cs = (bit_vector(to_unsigned(n, 8)) xor x"5a");
  check_4 <= r.b(2) = character'val(65 + (n + 1) mod 26)
             and r.b(4) = character'val(65 + (n / 26) mod 26)
             and r.d'length = 0 and r.b'length = 4;
end architecture;
