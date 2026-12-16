// BOM, mixed line ends, tabs, UTF-8 comment: café
module bom_mixed (input logic a,
				  output logic y);
	assign y = ~a; // €
endmodule
