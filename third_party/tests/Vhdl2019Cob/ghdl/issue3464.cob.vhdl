-- Vhdl2019Cob: hand-written self-checking variant of
-- GhdlGna/gna/issue3464/stmts.vhdl (GHDL testsuite, GPL-2.0-or-later).
-- VHDL-2019 (GHDL --std=19): LABELS on every kind of statement -- the
-- entity's own statement part (a labelled passive assertion), labelled
-- sequential statements in a procedure (variable assignment, if / elsif
-- / else, case, for loop with a labelled exit, while loop with a
-- labelled next), labelled concurrent statements (signal assignment,
-- conditional assignment, entity and component instances, a concurrent
-- procedure call, a process, a for generate), and ALTERNATIVE LABELS on
-- the branches of an if generate (`if a1 : ... elsif a2 : ... else a3 :
-- generate ... end a3;`) and of a case generate (`when c0 : '0' =>`).
-- The upstream checked GHDL's printing of the source; here every
-- statement computes something from `in` ports, and check_<n> ports are
-- TRUE for every input value.
-- EXPECTED TO FAIL: Surelog rejects the case generate over the bit
-- constant k (UH0701, Surelog #4664: a case generate over
-- character-literal choices).
entity e is
  port (a : in bit; y : out bit);
begin  -- line of 'begin' of e
  -- before ea
  ea : assert a = '1' or a = '0';  -- line of ea
end entity;

architecture arch of e is
begin
  y <= not a;
end architecture;

entity comp_e is
  port (i : in bit; o : out bit);
end entity;

architecture arch of comp_e is
begin
  o <= i;
end architecture;

entity issue3464 is
  port (a, b : in bit := '0';
        sel : in bit_vector(1 downto 0) := "00";
        q : out bit_vector(3 downto 0);
        check_1, check_2, check_3, check_4 : out boolean);
end entity;

architecture arch of issue3464 is
  constant k : bit := '1';
  signal s, t, u, ys, cs_o, pc_o, p_o : bit;
  signal fg_o : bit_vector(0 to 3);
  component comp_e is
    port (i : in bit; o : out bit);
  end component;

  -- a parity of x and y, the number of ones of sel in n
  procedure pr (x, y : bit; sv : bit_vector(1 downto 0);
                signal r : out bit; signal n : out bit) is
    variable v : bit;
    variable cnt : natural;
  begin  -- line of 'begin' of pr
    -- before s1
    s1 : v := x;  -- line of s1
    -- before i
    i : if y = '1' then  -- line of the header of i
      i1 : v := not v;
    -- before the elsif
    elsif x = '0'  -- inside the elsif
      and y = '1' then  -- line of the elsif (never taken)
      i2 : v := '1';
    -- before the else
    else  -- line of the else
      i3 : null;
    end if;  -- line of the end of i
    cnt := 0;
    -- before fl
    fl : for j in 0 to 3 loop  -- line of the header of fl
      e1 : exit fl when j > 1;
      cs : case sv(j) is  -- line of the header of cs
        when '1' =>
          c1 : cnt := cnt + 1;
        when others =>
          c2 : null;
      end case;
    end loop;
    -- before wl: count again with a while loop and a next
    wl : while cnt > 2 loop  -- never runs: cnt <= 2
      n1 : next wl;
    end loop;
    r <= v;
    n <= '1' when cnt = 1 else '0';
  end pr;
begin  -- line of 'begin' of arch
  -- before sa
  sa : s <= a xor b;  -- line of sa
  -- before ca
  ca : t <= '1' when s = '1' else  -- inside ca
            '0';  -- line of the end of ca

  -- before ie
  ie : entity work.e  -- inside ie
    port map (
      a => t,
      y => ys
    );  -- line of the end of ie

  -- before ic
  ic : comp_e port map (i => b, o => cs_o);  -- line of ic

  -- before pc
  pc : pr (a, b, sel, pc_o, u);  -- line of pc

  -- before p
  p : process (s)  -- line of the header of p
    variable v : bit;
  begin  -- line of 'begin' of p
    -- before st
    st : v := not s;  -- line of st
    p_o <= v;
  end process;  -- line of the end of p

  -- before fg
  fg : for j in 0 to 3 generate  -- line of the header of fg
    signal x : bit;
  begin  -- line of 'begin' of fg
    s1 : x <= s when j mod 2 = 0 else not s;
    fg_o(j) <= x;
  end generate;  -- line of the end of fg

  -- before ig
  ig : if a1 : k = '1' generate  -- line of the header of ig
    s2 : q(0) <= s;
  elsif a2 : k = '0' generate  -- line of the elsif generate
    s3 : q(0) <= '0';
  else a3 : generate  -- line of the else generate
    s4 : q(0) <= '1';
  end a3;
  end generate;

  -- before cg
  cg : case k generate  -- line of the header of cg
    when c0 : '0' =>  -- line of the first generate alternative
      s5 : q(1) <= '0';
    when others =>
      s6 : q(1) <= ys;
  end generate;

  q(2) <= pc_o;
  q(3) <= u;

  check_1 <= s = (a xor b) and t = s and ys = not s and p_o = not s and
             cs_o = b;
  check_2 <= pc_o = (a xor b) and
             u = (sel(0) xor sel(1));
  check_3 <= fg_o = (s, not s, s, not s);
  check_4 <= q(0) = s and q(1) = not s;
end architecture;
