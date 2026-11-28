// Systematic (6,4) stripes over eight independent GF(16) symbol columns.
module qa_code4(input wire [3:0] a, b, c, d, output wire [3:0] p, q);
    // Multiplication by x modulo x^4 + x + 1, with bit 0 the constant coefficient.
    function [3:0] twice;
        input [3:0] v;
        begin
            twice = {v[2:0], 1'b0} ^ (v[3] ? 4'h3 : 4'h0);
        end
    endfunction
    assign p = a ^ b ^ c ^ d;
    assign q = a ^ twice(b) ^ twice(twice(c)) ^ twice(twice(twice(d)));
endmodule

module qa_fix4(input wire [3:0] a, b, c, d, p, q, input wire [5:0] mask,
               output wire [3:0] x, y, z, w, output wire ok);
    // Multiplication by x modulo x^4 + x + 1, with bit 0 the constant coefficient.
    function [3:0] twice;
        input [3:0] v;
        begin
            twice = {v[2:0], 1'b0} ^ (v[3] ? 4'h3 : 4'h0);
        end
    endfunction
    function [3:0] scale;
        input [3:0] k, v;
        begin
            scale = (k[0] ? v : 4'd0) ^ (k[1] ? twice(v) : 4'd0) ^
                    (k[2] ? twice(twice(v)) : 4'd0) ^ (k[3] ? twice(twice(twice(v))) : 4'd0);
        end
    endfunction

    wire [2:0] count = {2'd0,mask[0]} + {2'd0,mask[1]} + {2'd0,mask[2]} +
                        {2'd0,mask[3]} + {2'd0,mask[4]} + {2'd0,mask[5]};
    assign ok = count <= 3'd2;
    wire [3:0] a0 = mask[0] ? 4'd0 : a;
    wire [3:0] b0 = mask[1] ? 4'd0 : b;
    wire [3:0] c0 = mask[2] ? 4'd0 : c;
    wire [3:0] d0 = mask[3] ? 4'd0 : d;
    wire [3:0] sp = p ^ a0 ^ b0 ^ c0 ^ d0;
    wire [3:0] sq = q ^ a0 ^ twice(b0) ^ twice(twice(c0)) ^ twice(twice(twice(d0)));

    // For erased a,b, solve the two surviving parity equations.
    wire [3:0] a_in_01 = scale(4'he, sq ^ scale(4'h2, sp));
    wire [3:0] b_in_01 = sp ^ a_in_01;
    // For erased a,c, solve the two surviving parity equations.
    wire [3:0] a_in_02 = scale(4'hb, sq ^ scale(4'h4, sp));
    wire [3:0] c_in_02 = sp ^ a_in_02;
    // For erased a,d, solve the two surviving parity equations.
    wire [3:0] a_in_03 = scale(4'h2, sq ^ scale(4'h8, sp));
    wire [3:0] d_in_03 = sp ^ a_in_03;
    // For erased b,c, solve the two surviving parity equations.
    wire [3:0] b_in_12 = scale(4'h7, sq ^ scale(4'h4, sp));
    wire [3:0] c_in_12 = sp ^ b_in_12;
    // For erased b,d, solve the two surviving parity equations.
    wire [3:0] b_in_13 = scale(4'hc, sq ^ scale(4'h8, sp));
    wire [3:0] d_in_13 = sp ^ b_in_13;
    // For erased c,d, solve the two surviving parity equations.
    wire [3:0] c_in_23 = scale(4'ha, sq ^ scale(4'h8, sp));
    wire [3:0] d_in_23 = sp ^ c_in_23;

    assign x = !ok ? 4'd0 : !mask[0] ? a :
               mask[1] ? a_in_01 :
               mask[2] ? a_in_02 :
               mask[3] ? a_in_03 :
               mask[4] ? scale(4'h1, sq) : sp;
    assign y = !ok ? 4'd0 : !mask[1] ? b :
               mask[0] ? b_in_01 :
               mask[2] ? b_in_12 :
               mask[3] ? b_in_13 :
               mask[4] ? scale(4'h9, sq) : sp;
    assign z = !ok ? 4'd0 : !mask[2] ? c :
               mask[0] ? c_in_02 :
               mask[1] ? c_in_12 :
               mask[3] ? c_in_23 :
               mask[4] ? scale(4'hd, sq) : sp;
    assign w = !ok ? 4'd0 : !mask[3] ? d :
               mask[0] ? d_in_03 :
               mask[1] ? d_in_13 :
               mask[2] ? d_in_23 :
               mask[4] ? scale(4'hf, sq) : sp;
endmodule

module qa_encode(input wire [127:0] data, output wire [191:0] stripe);
    wire [31:0] p, q;
    genvar j;
    generate for (j=0; j<8; j=j+1) begin : symbol
        qa_code4 code(.a(data[96+4*j +: 4]), .b(data[64+4*j +: 4]),
                      .c(data[32+4*j +: 4]), .d(data[4*j +: 4]),
                      .p(p[4*j +: 4]), .q(q[4*j +: 4]));
    end endgenerate
    assign stripe = {data, p, q};
endmodule

module qa_repair(input wire [191:0] stripe, input wire [5:0] mask,
                 output wire [127:0] data, output wire ok);
    wire [7:0] valid_symbols;
    genvar j;
    generate for (j=0; j<8; j=j+1) begin : symbol
        qa_fix4 fix(.a(stripe[160+4*j +: 4]), .b(stripe[128+4*j +: 4]),
                    .c(stripe[96+4*j +: 4]), .d(stripe[64+4*j +: 4]),
                    .p(stripe[32+4*j +: 4]), .q(stripe[4*j +: 4]), .mask(mask),
                    .x(data[96+4*j +: 4]), .y(data[64+4*j +: 4]),
                    .z(data[32+4*j +: 4]), .w(data[4*j +: 4]),
                    .ok(valid_symbols[j]));
    end endgenerate
    assign ok = valid_symbols[0];
endmodule
