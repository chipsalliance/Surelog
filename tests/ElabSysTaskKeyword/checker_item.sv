// A keyword after `$` where an elaboration system task may appear is a
// syntax error, not a crash (#4387).
checker c;
  $void();
endchecker
