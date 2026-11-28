// Two independently paced recorders, two replayable joined streams, and a repair port.
module quartet_archive(
    input wire clk, rst,
    input wire l_in_valid,
    input wire l_cut,
    input wire l_a_v0,
    input wire l_a_v1,
    input wire [3:0] l_a_m0,
    input wire [3:0] l_a_m1,
    input wire [15:0] l_a_pairs,
    input wire [7:0] l_a_lags,
    input wire l_b_v0,
    input wire l_b_v1,
    input wire [3:0] l_b_m0,
    input wire [3:0] l_b_m1,
    input wire [15:0] l_b_pairs,
    input wire [7:0] l_b_lags,
    input wire r_in_valid,
    input wire r_cut,
    input wire r_a_v0,
    input wire r_a_v1,
    input wire [3:0] r_a_m0,
    input wire [3:0] r_a_m1,
    input wire [15:0] r_a_pairs,
    input wire [7:0] r_a_lags,
    input wire r_b_v0,
    input wire r_b_v1,
    input wire [3:0] r_b_m0,
    input wire [3:0] r_b_m1,
    input wire [15:0] r_b_pairs,
    input wire [7:0] r_b_lags,
    input wire t0, t1, retry0, retry1,
    input wire [191:0] rx_stripe,
    input wire [5:0] erase,
    output wire l_ready, r_ready, v0, v1,
    output wire [191:0] stripe0, stripe1,
    output wire [127:0] repair_data,
    output wire repair_ok
);
    wire lv0, lv1, rv0, rv1;
    wire [63:0] lw0, lw1, rw0, rw1;

    reg [7:0] pos0;
    reg hl0, hr0;
    reg [63:0] dl0, dr0;
    wire [7:0] np0;
    wire nhl0, nhr0, rl0, rr0, send0, flush0;
    wire [63:0] ndl0, ndr0;
    wire [127:0] pair0;
    qa_gate gate0(
        .rst(rst), .retry(retry0), .t(t0), .pos(pos0), .hl(hl0), .hr(hr0),
        .dl(dl0), .dr(dr0), .rl(rl0), .rr(rr0), .v(v0), .pair(pair0), .send(send0), .flush(flush0)
    );
    qa_latch latch0(
        .pos(pos0), .hl(hl0), .hr(hr0), .dl(dl0), .dr(dr0),
        .rl(rl0), .rr(rr0), .send(send0), .flush(flush0),
        .vl(lv0), .vr(rv0), .wl(lw0), .wr(rw0),
        .np(np0), .nhl(nhl0), .nhr(nhr0), .ndl(ndl0), .ndr(ndr0)
    );
    qa_encode encoder0(.data(pair0), .stripe(stripe0));
    always @(posedge clk) begin
        pos0 <= np0;
        hl0 <= nhl0;
        hr0 <= nhr0;
        dl0 <= ndl0;
        dr0 <= ndr0;
    end

    reg [7:0] pos1;
    reg hl1, hr1;
    reg [63:0] dl1, dr1;
    wire [7:0] np1;
    wire nhl1, nhr1, rl1, rr1, send1, flush1;
    wire [63:0] ndl1, ndr1;
    wire [127:0] pair1;
    qa_gate gate1(
        .rst(rst), .retry(retry1), .t(t1), .pos(pos1), .hl(hl1), .hr(hr1),
        .dl(dl1), .dr(dr1), .rl(rl1), .rr(rr1), .v(v1), .pair(pair1), .send(send1), .flush(flush1)
    );
    qa_latch latch1(
        .pos(pos1), .hl(hl1), .hr(hr1), .dl(dl1), .dr(dr1),
        .rl(rl1), .rr(rr1), .send(send1), .flush(flush1),
        .vl(lv1), .vr(rv1), .wl(lw1), .wr(rw1),
        .np(np1), .nhl(nhl1), .nhr(nhr1), .ndl(ndl1), .ndr(ndr1)
    );
    qa_encode encoder1(.data(pair1), .stripe(stripe1));
    always @(posedge clk) begin
        pos1 <= np1;
        hl1 <= nhl1;
        hr1 <= nhr1;
        dl1 <= ndl1;
        dr1 <= ndr1;
    end

    duplex_replay recorder_l(
        .clk(clk), .rst(rst), .in_valid(l_in_valid), .cut(l_cut),
        .a_v0(l_a_v0), .a_v1(l_a_v1), .a_m0(l_a_m0), .a_m1(l_a_m1),
        .a_pairs(l_a_pairs), .a_lags(l_a_lags),
        .b_v0(l_b_v0), .b_v1(l_b_v1), .b_m0(l_b_m0), .b_m1(l_b_m1),
        .b_pairs(l_b_pairs), .b_lags(l_b_lags),
        .t0(rl0), .t1(rl1), .retry0(flush0), .retry1(flush1), .in_ready(l_ready),
        .v0(lv0), .v1(lv1), .w0(lw0), .w1(lw1)
    );

    duplex_replay recorder_r(
        .clk(clk), .rst(rst), .in_valid(r_in_valid), .cut(r_cut),
        .a_v0(r_a_v0), .a_v1(r_a_v1), .a_m0(r_a_m0), .a_m1(r_a_m1),
        .a_pairs(r_a_pairs), .a_lags(r_a_lags),
        .b_v0(r_b_v0), .b_v1(r_b_v1), .b_m0(r_b_m0), .b_m1(r_b_m1),
        .b_pairs(r_b_pairs), .b_lags(r_b_lags),
        .t0(rr0), .t1(rr1), .retry0(flush0), .retry1(flush1), .in_ready(r_ready),
        .v0(rv0), .v1(rv1), .w0(rw0), .w1(rw1)
    );

    qa_repair repair(.stripe(rx_stripe), .mask(erase), .data(repair_data), .ok(repair_ok));
endmodule
