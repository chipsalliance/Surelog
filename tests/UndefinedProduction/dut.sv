// LRM 18.17: every production a randsequence rule names -- and its start
// production -- must be defined in that randsequence.  `secondi` (a typo,
// sv-tests aborting_productions_break_and_return_2_fail) and the start
// `nostart` are the two errors; `ok` uses the if / repeat / weight forms legally.
function int bad();
  int x;
  randsequence (main)
    main : first secondi;
    first : { x = 1; };
    second : { x = 2; };
  endsequence
  randsequence (nostart)
    a : { x = 3; };
  endsequence
  return x;
endfunction

function int ok(bit sel);
  int x;
  randsequence (main)
    main : first second | third := 2;
    first : if (sel) second else third;
    second : repeat (2) third;
    third : fourth;
    fourth : { x = x + 1; };
  endsequence
  return x;
endfunction
