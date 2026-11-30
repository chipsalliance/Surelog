// LRM A.6.12: rs_case_item ::= case_item_expression {, case_item_expression}
// : production_item ; | default [:] production_item ;  -- every item ends
// with a semicolon, which the grammar did not accept (sv-tests
// case_production_statements_0).
function int F(int sel);
  int x;
  randsequence (main)
    main : case (sel)
        0 : zero;
        1, 2 : first;
        default : other;
    endcase;
    zero : { x = 0; };
    first : { x = 10; };
    other : { x = 3; };
  endsequence
  return x;
endfunction
