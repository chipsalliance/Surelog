// An assignment pattern keyed by INDEX on an array of structs: its keys
// `10` / `20` name elements, not members of the element struct.  They were
// matched against the struct's members and reported "Undefined pattern key"
// (hdlconvertor std2017 p633).
module top;
  typedef enum {ON, OFF} switch_e;
  typedef struct {switch_e sw; string s;} pair_t;
  pair_t va[int] = '{10:'{OFF, "switch10"}, 20:'{ON, "switch20"}};
endmodule
