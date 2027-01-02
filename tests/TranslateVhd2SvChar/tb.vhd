-- Characters and scalar attributes in a testbench, translated by -vhd2sv
-- (Surelog #5056): CHARACTER objects and literals, a string's element,
-- 'IMAGE of a character, an enumeration of character literals and its
-- ordering, T'POS, T'VAL, T'SUCC, T'PRED, T'LEFTOF and T'RIGHTOF of
-- enumerations, of characters and of ascending and descending integer
-- subtypes, and a real by a universal integer.
entity tb is
end;

architecture sim of tb is
  type digit is ('0', '1', '2', X);
  type state is (idle, run, done);
  subtype up is integer range 0 to 15;
  subtype dn is integer range 15 downto 0;
  signal cs : character := 'q';
begin
  process
    variable c : character;
    variable s : string(1 to 5) := "hello";
    variable d : digit := '1';
    variable st : state := idle;
    variable r : real;
  begin
    c := 'A';
    report "char " & c & " " & character'image(c) & " "
      & integer'image(character'pos(c));
    c := s(2);
    s(1) := character'val(character'pos(c) - 32);
    report "string " & s & " " & boolean'image(c = 'e')
      & boolean'image(c < 'f');
    c := character'succ(c);
    report "succ " & c & character'pred(c);
    report "digit " & digit'image(d) & " " & digit'image(digit'succ(d))
      & " " & digit'image(X) & " " & boolean'image(d < '2')
      & integer'image(digit'pos(X));
    st := state'val(2);
    report "state " & state'image(st) & " " & state'image(state'pred(st))
      & " " & state'image(state'leftof(run)) & " "
      & state'image(state'rightof(run));
    report "int " & integer'image(up'leftof(5)) & " "
      & integer'image(up'rightof(5)) & " " & integer'image(dn'leftof(5))
      & " " & integer'image(dn'rightof(5)) & " " & integer'image(up'succ(5));
    r := real(character'pos(c)) * 0.5;
    report "real " & real'image(r) & " " & real'image(2.0 * real(up'pos(3)));
    cs <= c;
    wait for 1 ns;
    report "signal " & cs;
    wait;
  end process;
end;
