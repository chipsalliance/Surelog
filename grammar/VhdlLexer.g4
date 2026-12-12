/*
 VHDL-2019 (IEEE Std 1076-2019) lexer grammar for Surelog.

 Derived from hdlConvertor's VHDL-2008 grammar (grammars/vhdlLexer.g4,
 https://github.com/Nic30/hdlConvertor, commit 03c081a30785):

   Copyright (c) 2015 Nic30
   Licensed under the MIT License; see LICENSE.hdlConvertor in this directory.

 Changes for Surelog: grammar renamed VhdlLexer; VHDL-2019 additions are
 marked "VHDL-2019" where they occur.  The modifications are

   Copyright 2026 Alain Dargelas
   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License.  You may obtain a copy
   of the License at http://www.apache.org/licenses/LICENSE-2.0
*/


lexer grammar VhdlLexer;

@lexer::members {
  // The type of the last token on the default channel: an apostrophe after
  // a name, a closing bracket or `all` is the tick of an attribute or of a
  // qualified expression, anywhere else it opens a character literal.
  size_t lastTokenType = 0;
  std::unique_ptr<antlr4::Token> nextToken() override {
    std::unique_ptr<antlr4::Token> t = antlr4::Lexer::nextToken();
    if (t->getChannel() == antlr4::Token::DEFAULT_CHANNEL)
      lastTokenType = t->getType();
    return t;
  }
  // %abc% (LRM-93 13.10, a percent sign replacing both quotation marks):
  // the same string as "abc", %% inside being one percent sign.
  static std::string percentString(const std::string& t) {
    std::string out = "\"";
    for (size_t i = 1; i + 1 < t.size(); ++i) {
      out.push_back(t[i]);
      if (t[i] == '%') ++i;
    }
    out.push_back('"');
    return out;
  }
  static std::string percentBitString(std::string t) {
    for (char& c : t)
      if (c == '%') c = '"';
    return t;
  }
  bool tickIsCharacter() const {
    switch (lastTokenType) {
      case BASIC_IDENTIFIER:
      case EXTENDED_IDENTIFIER:
      case RPAREN:
      case RSQUARE_BR:
      case KW_ALL:
      case KW_SUBTYPE:
      case KW_DEFAULT:
      case KW_PROPERTY:
      case KW_SEQUENCE:
      case KW_VUNIT:
      case KW_PARAMETER:
      case STRING_LITERAL:
      case CHARACTER_LITERAL:
        return false;
      default:
        // A PSL word is an identifier everywhere but in a PSL construct.
        return lastTokenType < PSL_CLOCK || lastTokenType > PSL_INHERIT;
    }
  }
}

// case insensitive chars
fragment A:('a'|'A');
fragment B:('b'|'B');
fragment C:('c'|'C');
fragment D:('d'|'D');
fragment E:('e'|'E');
fragment F:('f'|'F');
fragment G:('g'|'G');
fragment H:('h'|'H');
fragment I:('i'|'I');
fragment J:('j'|'J');
fragment K:('k'|'K');
fragment L:('l'|'L');
fragment M:('m'|'M');
fragment N:('n'|'N');
fragment O:('o'|'O');
fragment P:('p'|'P');
fragment Q:('q'|'Q');
fragment R:('r'|'R');
fragment S:('s'|'S');
fragment T:('t'|'T');
fragment U:('u'|'U');
fragment V:('v'|'V');
fragment W:('w'|'W');
fragment X:('x'|'X');
fragment Y:('y'|'Y');
fragment Z:('z'|'Z');


fragment EXTENDED_DIGIT: DIGIT | LETTER;
fragment BASE_SPECIFIER: B | O | X | U B | U O | U X | S B | S O | S X | D;
// [note] GRAPHIC_CHARACTER group was reworked in order to resolve Ambiguity
fragment GRAPHIC_CHARACTER:
        SPECIAL_CHARACTER
      | LETTER_OR_DIGIT
      | OTHER_SPECIAL_CHARACTER
;
fragment SPECIAL_CHARACTER:
    HASHTAG | AMPERSAND | APOSTROPHE | LPAREN | RPAREN | MUL | PLUS
  | COMMA | MINUS | DOT | DIV | COLON | SEMI | LT | EQ
  | GT | QUESTIONMARK | AT | '[' | ']' | UNDERSCORE | GRAVE_ACCENT | BAR;

fragment OTHER_SPECIAL_CHARACTER:
    '!' | '$' | '%' | UP  | '{' | '}' | '~'
  | SPACE_CHARACTER
  // ISO 8859-1: the no-break space to the inverted question mark, and the
  // two signs among the letters.
  | '\u00A0'..'\u00BF' | '\u00D7' | '\u00F7';

fragment LETTER_OR_DIGIT: LETTER | DIGIT;
fragment LETTER: 'A'..'Z' | 'a'..'z'
  | '\u00C0'..'\u00D6' | '\u00D8'..'\u00F6' | '\u00F8'..'\u00FF';


KW_PROCESS: P R O C E S S;
KW_CONTEXT: C O N T E X T;
KW_POSTPONED: P O S T P O N E D;
KW_LINKAGE: L I N K A G E;
KW_COMPONENT: C O M P O N E N T;
KW_ABS: A B S;
KW_DEFAULT: D E F A U L T;
// VHDL-2019: reserved words added by IEEE 1076-2019
KW_PRIVATE: P R I V A T E;
KW_VIEW: V I E W;
KW_THEN: T H E N;
KW_BLOCK: B L O C K;
KW_REM: R E M;
KW_INERTIAL: I N E R T I A L;
KW_NEXT: N E X T;
KW_ENTITY: E N T I T Y;
KW_ON: O N;
KW_GROUP: G R O U P;
KW_XNOR: X N O R;
KW_FILE: F I L E;
KW_PURE: P U R E;
KW_GUARDED: G U A R D E D;
KW_GENERIC: G E N E R I C;
KW_RANGE: R A N G E;
KW_ELSE: E L S E;
KW_USE: U S E;
KW_SHARED: S H A R E D;
KW_MOD: M O D;
KW_LOOP: L O O P;
KW_RECORD: R E C O R D;
KW_SIGNAL: S I G N A L;
KW_REJECT: R E J E C T;
KW_BEGIN: B E G I N;
KW_SLA: S L A;
KW_DISCONNECT: D I S C O N N E C T;
KW_OF: O F;
KW_PROCEDURE: P R O C E D U R E;
KW_SRL: S R L;
KW_VUNIT: V U N I T;
KW_ATTRIBUTE: A T T R I B U T E;
KW_VARIABLE: V A R I A B L E;
KW_PROPERTY: P R O P E R T Y;
KW_UNAFFECTED: U N A F F E C T E D;
KW_XOR: X O R;
KW_REGISTER: R E G I S T E R;
KW_SUBTYPE: S U B T Y P E;
KW_TO: T O;
KW_NEW: N E W;
KW_REPORT: R E P O R T;
KW_CONSTANT: C O N S T A N T;
KW_BUFFER: B U F F E R;
KW_BODY: B O D Y;
KW_AFTER: A F T E R;
KW_TRANSPORT: T R A N S P O R T;
KW_FUNCTION: F U N C T I O N;
KW_END: E N D;
KW_SELECT: S E L E C T;
KW_OR: O R;
KW_LIBRARY: L I B R A R Y;
KW_ELSIF: E L S I F;
KW_SLL: S L L;
KW_MAP: M A P;
KW_SRA: S R A;
KW_PROTECTED: P R O T E C T E D;
KW_DOWNTO: D O W N T O;
KW_LABEL: L A B E L;
KW_ALL: A L L;
KW_ALIAS: A L I A S;
KW_GENERATE: G E N E R A T E;
KW_NOR: N O R;
KW_IN: I N;
KW_RELEASE: R E L E A S E;
KW_EXIT: E X I T;
KW_RETURN: R E T U R N;
KW_WITH: W I T H;
KW_UNTIL: U N T I L;
KW_AND: A N D;
KW_INOUT: I N O U T;
KW_WAIT: W A I T;
KW_NAND: N A N D;
KW_ARRAY: A R R A Y;
KW_FORCE: F O R C E;
KW_WHILE: W H I L E;
KW_IMPURE: I M P U R E;
KW_PACKAGE: P A C K A G E;
KW_UNITS: U N I T S;
KW_ASSERT: A S S E R T;
KW_PARAMETER: P A R A M E T E R;
KW_SEVERITY: S E V E R I T Y;
KW_LITERAL: L I T E R A L;
KW_FOR: F O R;
KW_ROR: R O R;
KW_IF: I F;
KW_OUT: O U T;
KW_ROL: R O L;
KW_IS: I S;
KW_SEQUENCE: S E Q U E N C E;
KW_OTHERS: O T H E R S;
KW_TYPE: T Y P E;
KW_CASE: C A S E;
KW_NOT: N O T;
KW_CONFIGURATION: C O N F I G U R A T I O N;
KW_OPEN: O P E N;
KW_ARCHITECTURE: A R C H I T E C T U R E;
KW_BUS: B U S;
KW_ACCESS: A C C E S S;
KW_WHEN: W H E N;
KW_PORT: P O R T;
KW_NULL: N U L L;

// PSL (IEEE 1850, the VHDL flavour of LRM 1076-2008 clause 1.3.3).  These
// words are tokens of their own only so that the PSL rules need no
// predicate: the `identifier` rule takes every one of them back, so they
// stay ordinary identifiers in VHDL text.  Keep PSL_CLOCK first and
// PSL_INHERIT last (tickIsCharacter and the parser rely on the range).
PSL_CLOCK: C L O C K;
PSL_ALWAYS: A L W A Y S;
PSL_NEVER: N E V E R;
PSL_EVENTUALLY: E V E N T U A L L Y;
PSL_BEFORE: B E F O R E;
PSL_ABORT: A B O R T;
PSL_SYNC_ABORT: S Y N C '_' A B O R T;
PSL_ASYNC_ABORT: A S Y N C '_' A B O R T;
PSL_WITHIN: W I T H I N;
PSL_NEXT_A: N E X T '_' A;
PSL_NEXT_E: N E X T '_' E;
PSL_NEXT_EVENT: N E X T '_' E V E N T;
PSL_NEXT_EVENT_A: N E X T '_' E V E N T '_' A;
PSL_NEXT_EVENT_E: N E X T '_' E V E N T '_' E;
PSL_ASSUME: A S S U M E;
PSL_ASSUME_GUARANTEE: A S S U M E '_' G U A R A N T E E;
PSL_RESTRICT: R E S T R I C T;
PSL_RESTRICT_GUARANTEE: R E S T R I C T '_' G U A R A N T E E;
PSL_COVER: C O V E R;
PSL_FAIRNESS: F A I R N E S S;
PSL_STRONG: S T R O N G;
PSL_VPROP: V P R O P;
PSL_VMODE: V M O D E;
PSL_INHERIT: I N H E R I T;

BASIC_IDENTIFIER:
      LETTER ( ( UNDERSCORE )? LETTER_OR_DIGIT )*
;
EXTENDED_IDENTIFIER:
      BACKSLASH (GRAPHIC_CHARACTER | (BACKSLASH BACKSLASH))+ BACKSLASH
;
DECIMAL_LITERAL: INTEGER ( DOT INTEGER )? ( EXPONENT )?;
INTEGER: DIGIT ( ( UNDERSCORE )? DIGIT )*;
fragment EXPONENT: E ( PLUS )? INTEGER | E MINUS INTEGER;
fragment BASE: INTEGER;
fragment BASED_INTEGER:
      EXTENDED_DIGIT ( ( UNDERSCORE )? EXTENDED_DIGIT )*
;
// LRM 15.10: a colon may replace both sharps of a based literal.
BASED_LITERAL:
      BASE HASHTAG BASED_INTEGER ( DOT BASED_INTEGER )? HASHTAG ( EXPONENT )?
    | BASE COLON BASED_INTEGER ( DOT BASED_INTEGER )? COLON ( EXPONENT )?
;
CHARACTER_LITERAL: APOSTROPHE { tickIsCharacter() }?
                    (GRAPHIC_CHARACTER | DBLQUOTE | BACKSLASH)
                   APOSTROPHE
;
STRING_LITERAL: DBLQUOTE (GRAPHIC_CHARACTER | DBLQUOTE DBLQUOTE | BACKSLASH )* DBLQUOTE;
PERCENT_BIT_STRING_LITERAL: ( INTEGER )? BASE_SPECIFIER '%' (
   GRAPHIC_CHARACTER ( ( UNDERSCORE )? GRAPHIC_CHARACTER )*
   )? '%'
    { setText(percentBitString(getText())); } -> type(BIT_STRING_LITERAL);
PERCENT_STRING_LITERAL: '%' ( ~[%"\r\n\u000B\f] | '%%' )* '%'
    { setText(percentString(getText())); } -> type(STRING_LITERAL);
BIT_STRING_LITERAL: ( INTEGER )? BASE_SPECIFIER DBLQUOTE (
   // BIT_VALUE
   GRAPHIC_CHARACTER ( ( UNDERSCORE )? GRAPHIC_CHARACTER )*
   )? DBLQUOTE;
// [TODO] tool_directive removed

// A comment ends at any format effector that ends a line (LRM 15.3):
// a file with CR-only line endings has no LF at all.
COMMENT: '--' ( ~[\n\r\u000B\f] )* -> channel(HIDDEN);
BLOCK_COMMENT: '/*' .*? '*/' -> channel(HIDDEN);
TAB: ( '\t' )+ -> skip;
SPACE: ( SPACE_CHARACTER )+ -> skip;
NEWLINE: '\n' -> skip;
CR: [\r\u000B\f] -> skip;

SPACE_CHARACTER: ' ';
DBLQUOTE: '"';
UNDERSCORE: '_';
DIGIT:  '0'..'9';
SEMI: ';';
LPAREN: '(';
RPAREN: ')';
LSQUARE_BR: '[';
RSQUARE_BR: ']';
APOSTROPHE: '\'';
SHIFT_LEFT: '<<';
SHIFT_RIGHT: '>>';
AT: '@';
HASHTAG: '#';
COMMA: ',';
DOT: '.';
QUESTIONMARK: '?';
COLON: ':';
EQ: '=';
NE: '/=';
LT: '<';
GT: '>';
GE: '>=';
EQ_MATCH: '?=';
NE_MATCH: '?/=';
LT_MATCH: '?<';
LE_MATCH: '?<=';
GT_MATCH: '?>';
GE_MATCH: '?>=';
PLUS: '+';
MINUS: '-';
AMPERSAND: '&';
BAR: '|';
BACKSLASH: '\\';
MUL: '*';
DIV: '/';
DOUBLESTAR: '**';
CONASGN: '<=';
GRAVE_ACCENT: '`';
UP: '^';
VARASGN: ':=';
BOX: '<>';
ARROW: '=>';
COND_OP: '?' '?';
// PSL operators.  None of these character sequences can occur in VHDL text
// outside of a literal or a comment.
PSL_IMPL: '->';
PSL_IFF: '<->';
PSL_SUFFIX_OVERLAP: '|->';
PSL_SUFFIX_NONOVERLAP: '|=>';
PSL_ANDAND: '&&';
PSL_OROR: '||';
PSL_REP_STAR: '[*';
PSL_REP_PLUS: '[+]';
PSL_REP_EQ: '[=';
PSL_REP_GOTO: '[->';
LBRACE: '{';
RBRACE: '}';
EXCL: '!';
