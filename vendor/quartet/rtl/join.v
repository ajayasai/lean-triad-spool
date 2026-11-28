// Pair two recorder outputs. The external word is always formed from held values.
module qa_gate (
    input wire rst, retry, t,
    input wire [7:0] pos,
    input wire hl, hr,
    input wire [63:0] dl, dr,
    output wire rl, rr, v,
    output wire [127:0] pair,
    output wire send, flush
);
    assign flush = rst || retry || pos > 8'd129;
    assign v = !flush && hl && hr;
    assign send = v && t;
    wire refill = send && pos < 8'd128;
    assign rl = !flush && (pos == 8'd129 ? send : (!hl || refill));
    assign rr = !flush && (pos == 8'd129 ? send : (!hr || refill));
    assign pair = v ? {dl, dr} : 128'b0;
endmodule

// One edge of the two holding registers and the public packet position.
module qa_latch (
    input wire [7:0] pos,
    input wire hl, hr,
    input wire [63:0] dl, dr,
    input wire rl, rr, send, flush, vl, vr,
    input wire [63:0] wl, wr,
    output wire [7:0] np,
    output wire nhl, nhr,
    output wire [63:0] ndl, ndr
);
    wire trailer = pos == 8'd129;
    // At 129 the source still owns its word until the public transfer. An
    // empty register may copy the word while source ready remains low.
    wire grab_l = vl && (trailer ? !hl && !send : rl);
    wire grab_r = vr && (trailer ? !hr && !send : rr);
    assign np = flush || (send && trailer) ? 8'b0 : send ? pos + 8'd1 : pos;
    assign nhl = !flush && (grab_l || (!send && hl));
    assign nhr = !flush && (grab_r || (!send && hr));
    wire hold_old = !(flush || send);
    assign ndl = (!flush && grab_l) ? wl : hold_old ? dl : 64'b0;
    assign ndr = (!flush && grab_r) ? wr : hold_old ? dr : 64'b0;
endmodule
