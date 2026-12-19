-- Vhdl2019Cob: hand-written self-checking variant of
-- NvcRegress/regress/attr20.vhd (nvc, GPL-3.0-or-later).
-- VHDL-2019 (LRM 16.2.5, the example of its page 282): 'PATH_NAME,
-- 'INSTANCE_NAME and 'SIMPLE_NAME of an entity, its generic, its port and
-- an architecture signal, inside an instance and inside the instances of
-- a for generate (`:attr20:g(1):v:s`), and 'PATH_NAME of a package and
-- its constant (`:work:attr20_pkg:c`).  The upstream also named the
-- variables of protected types and subprograms, which synthesis does not
-- keep; here each instance compares its names with the path its parent
-- passes as a string generic, built from the parent's own 'path_name and
-- 'instance_name (so the names hold under a testbench too), adds the
-- result to data from `in` ports, and each check_<n> port is TRUE for
-- every input.
-- EXPECTED TO FAIL: check_3 is not proven on read_uhdm's netlist: Surelog
-- folds C'path_name to the using entity's path and leaves
-- work.attr20_pkg'path_name unfolded (Surelog #4738).
package attr20_pkg is
  constant C : integer := 42;
end package;

use work.attr20_pkg.all;

entity attr20_e is
  generic ( G : integer; PATH, INST : string );
  port ( P : in integer range 0 to 255;
         o : out integer;
         ok_path, ok_inst, ok_pkg : out boolean );
end entity;

architecture a of attr20_e is
  signal S : bit_vector(1 to G);
begin
  o <= P + C + G;
  ok_path <= attr20_e'path_name = PATH and G'path_name = PATH & "g"
             and P'path_name = PATH & "p" and S'path_name = PATH & "s"
             and S'simple_name = "s";
  ok_inst <= attr20_e'instance_name = INST and S'instance_name = INST & "s";
  ok_pkg <= work.attr20_pkg'path_name = ":work:attr20_pkg:"
            and C'path_name = ":work:attr20_pkg:c";
end architecture;

entity attr20 is
  port ( x : in integer range 0 to 255 := 0;
         y : out integer;
         check_1, check_2, check_3, check_4, check_5 : out boolean );
end entity;

architecture test of attr20 is
  -- (nvc 1.23.1 evaluates attr20'path_name in a generic map as the
  -- instance's path; the parent's names go through constants.)
  constant HERE : string := attr20'path_name;
  constant HERE_I : string := attr20'instance_name;
  signal o : integer;
  signal okp, oki, okk : boolean;
  type int_arr is array (0 to 1) of integer;
  type bool_arr is array (0 to 1) of boolean;
  signal go : int_arr;
  signal gp, gk : bool_arr;
begin
  u: entity work.attr20_e
    generic map (G => 3, PATH => HERE & "u:",
                 INST => HERE_I & "u@attr20_e(a):")
    port map (P => x, o => o, ok_path => okp, ok_inst => oki, ok_pkg => okk);

  g: for i in 0 to 1 generate
    v: entity work.attr20_e
      generic map (G => 2,
                   PATH => HERE & "g(" & integer'image(i) & "):v:",
                   INST => HERE_I & "g(" & integer'image(i)
                           & "):v@attr20_e(a):")
      port map (P => x, o => go(i), ok_path => gp(i), ok_inst => open,
                ok_pkg => gk(i));
  end generate;

  y <= o;
  check_1 <= okp and o = x + 45;
  check_2 <= oki;
  check_3 <= okk and gk(0) and gk(1);
  check_4 <= gp(0) and gp(1);
  check_5 <= go(0) = x + 44 and go(1) = x + 44;
end architecture;
