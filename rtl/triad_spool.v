// Two independent Quartet acquisition hierarchies feed a shared receipt window.
module triad_spool(
    input wire clk,
    input wire rst,
    input wire [139:0] cap_a,
    input wire [139:0] cap_b,
    input wire [1:0] live_ready,
    input wire [1:0] live_retry,
    input wire [5:0] pick,
    input wire [2:0] take,
    input wire [2:0] ack,
    input wire [5:0] ack_slot,
    input wire [47:0] ack_tag,
    input wire commit_ready,
    input wire [1:0] rd_layout,
    input wire [2:0] rd_present,
    input wire [191:0] rd_nodes,
    output wire [3:0] acq_ready,
    output wire [1:0] live_valid,
    output wire [191:0] live_a,
    output wire [191:0] live_b,
    output wire [2:0] node_valid,
    output wire [47:0] node_tag,
    output wire [191:0] node_data,
    output wire cv,
    output wire [15:0] cert_tag,
    output wire cert_src,
    output wire [7:0] cert_pos,
    output wire [1:0] cert_layout,
    output wire [2:0] cert_nodes,
    output wire rd_ok,
    output wire [127:0] rd_data
);
    reg [1:0] head;
    wire [1:0] n_head;
    reg [2:0] count;
    wire [2:0] n_count;
    reg [15:0] tag;
    wire [15:0] n_tag;
    reg [1:0] layout;
    wire [1:0] n_layout;
    reg turn;
    wire n_turn;
    reg [7:0] pa;
    wire [7:0] n_pa;
    reg [7:0] pb;
    wire [7:0] n_pb;
    wire flush, pop, ca, cb, push, hq;
    wire [1:0] tail;
    wire va, vb;
    wire [191:0] sa, sb;
    wire [191:0] recovered_order;
    wire [5:0] missing;
    (* keep *) wire [127:0] unused_read_data;
    (* keep *) wire unused_read_ok;
    ts_gather inverse(rd_layout,rd_present,rd_nodes[63:0],rd_nodes[127:64],rd_nodes[191:128],recovered_order,missing);
    wire [191:0] in_stripe = turn ? sb : sa;
    wire [7:0] in_pos = turn ? pb : pa;

    quartet_archive engine_a(
        .clk(clk),
        .rst(flush),
        .l_in_valid(cap_a[139]),
        .l_cut(cap_a[138]),
        .l_a_v0(cap_a[137]),
        .l_a_v1(cap_a[136]),
        .l_a_m0(cap_a[135:132]),
        .l_a_m1(cap_a[131:128]),
        .l_a_pairs(cap_a[127:112]),
        .l_a_lags(cap_a[111:104]),
        .l_b_v0(cap_a[103]),
        .l_b_v1(cap_a[102]),
        .l_b_m0(cap_a[101:98]),
        .l_b_m1(cap_a[97:94]),
        .l_b_pairs(cap_a[93:78]),
        .l_b_lags(cap_a[77:70]),
        .r_in_valid(cap_a[69]),
        .r_cut(cap_a[68]),
        .r_a_v0(cap_a[67]),
        .r_a_v1(cap_a[66]),
        .r_a_m0(cap_a[65:62]),
        .r_a_m1(cap_a[61:58]),
        .r_a_pairs(cap_a[57:42]),
        .r_a_lags(cap_a[41:34]),
        .r_b_v0(cap_a[33]),
        .r_b_v1(cap_a[32]),
        .r_b_m0(cap_a[31:28]),
        .r_b_m1(cap_a[27:24]),
        .r_b_pairs(cap_a[23:8]),
        .r_b_lags(cap_a[7:0]),
        .t0(live_ready[0]),
        .t1(ca),
        .retry0(live_retry[0]),
        .retry1(1'b0),
        .rx_stripe(recovered_order),
        .erase(missing),
        .l_ready(acq_ready[3]),
        .r_ready(acq_ready[2]),
        .v0(live_valid[0]),
        .v1(va),
        .stripe0(live_a),
        .stripe1(sa),
        .repair_data(rd_data),
        .repair_ok(rd_ok)
    );
    quartet_archive engine_b(
        .clk(clk),
        .rst(flush),
        .l_in_valid(cap_b[139]),
        .l_cut(cap_b[138]),
        .l_a_v0(cap_b[137]),
        .l_a_v1(cap_b[136]),
        .l_a_m0(cap_b[135:132]),
        .l_a_m1(cap_b[131:128]),
        .l_a_pairs(cap_b[127:112]),
        .l_a_lags(cap_b[111:104]),
        .l_b_v0(cap_b[103]),
        .l_b_v1(cap_b[102]),
        .l_b_m0(cap_b[101:98]),
        .l_b_m1(cap_b[97:94]),
        .l_b_pairs(cap_b[93:78]),
        .l_b_lags(cap_b[77:70]),
        .r_in_valid(cap_b[69]),
        .r_cut(cap_b[68]),
        .r_a_v0(cap_b[67]),
        .r_a_v1(cap_b[66]),
        .r_a_m0(cap_b[65:62]),
        .r_a_m1(cap_b[61:58]),
        .r_a_pairs(cap_b[57:42]),
        .r_a_lags(cap_b[41:34]),
        .r_b_v0(cap_b[33]),
        .r_b_v1(cap_b[32]),
        .r_b_m0(cap_b[31:28]),
        .r_b_m1(cap_b[27:24]),
        .r_b_pairs(cap_b[23:8]),
        .r_b_lags(cap_b[7:0]),
        .t0(live_ready[1]),
        .t1(cb),
        .retry0(live_retry[1]),
        .retry1(1'b0),
        .rx_stripe(192'b0),
        .erase(6'b0),
        .l_ready(acq_ready[1]),
        .r_ready(acq_ready[0]),
        .v0(live_valid[1]),
        .v1(vb),
        .stripe0(live_b),
        .stripe1(sb),
        .repair_data(unused_read_data),
        .repair_ok(unused_read_ok)
    );
    ts_admit admission(rst,head,count,turn,hq,commit_ready,flush,cv,pop,ca,cb,tail);
    ts_advance schedule(head,count,tag,layout,turn,pa,pb,flush,pop,ca,cb,va,vb,
                        push,n_head,n_count,n_tag,n_layout,n_turn,n_pa,n_pb);
    always @(posedge clk) begin
        head <= n_head;
        count <= n_count;
        tag <= n_tag;
        layout <= n_layout;
        turn <= n_turn;
        pa <= n_pa;
        pb <= n_pb;
    end

    // Physical slot 0.
    reg [15:0] tag0;
    wire [15:0] n_tag0;
    reg src0;
    wire n_src0;
    reg [7:0] pos0;
    wire [7:0] n_pos0;
    reg [1:0] layout0;
    wire [1:0] n_layout0;
    reg [191:0] stripe0;
    wire [191:0] n_stripe0;
    reg [2:0] issued0;
    wire [2:0] n_issued0;
    reg [2:0] acked0;
    wire [2:0] n_acked0;
    wire q0, clear0, load0;
    wire [2:0] offer0, issue0, receipt0;
    wire [63:0] f00, f01, f02;
    wire [29:0] m0 = {tag0,src0,pos0,layout0,acked0};
    ts_quorum quorum0(acked0,q0);
    ts_route route0(2'd0,head,count,q0,issued0,tag0,flush,pop,tail,push,pick,take,ack,ack_slot,ack_tag,
                    offer0,issue0,receipt0,clear0,load0);
    ts_row slot0(tag0,src0,pos0,layout0,stripe0,issued0,acked0,issue0,receipt0,clear0,load0,
                 tag,turn,in_pos,layout,in_stripe,n_tag0,n_src0,n_pos0,n_layout0,n_stripe0,n_issued0,n_acked0);
    ts_scatter disperse0(layout0,stripe0,f00,f01,f02);
    always @(posedge clk) begin
        tag0 <= n_tag0;
        src0 <= n_src0;
        pos0 <= n_pos0;
        layout0 <= n_layout0;
        stripe0 <= n_stripe0;
        issued0 <= n_issued0;
        acked0 <= n_acked0;
    end

    // Physical slot 1.
    reg [15:0] tag1;
    wire [15:0] n_tag1;
    reg src1;
    wire n_src1;
    reg [7:0] pos1;
    wire [7:0] n_pos1;
    reg [1:0] layout1;
    wire [1:0] n_layout1;
    reg [191:0] stripe1;
    wire [191:0] n_stripe1;
    reg [2:0] issued1;
    wire [2:0] n_issued1;
    reg [2:0] acked1;
    wire [2:0] n_acked1;
    wire q1, clear1, load1;
    wire [2:0] offer1, issue1, receipt1;
    wire [63:0] f10, f11, f12;
    wire [29:0] m1 = {tag1,src1,pos1,layout1,acked1};
    ts_quorum quorum1(acked1,q1);
    ts_route route1(2'd1,head,count,q1,issued1,tag1,flush,pop,tail,push,pick,take,ack,ack_slot,ack_tag,
                    offer1,issue1,receipt1,clear1,load1);
    ts_row slot1(tag1,src1,pos1,layout1,stripe1,issued1,acked1,issue1,receipt1,clear1,load1,
                 tag,turn,in_pos,layout,in_stripe,n_tag1,n_src1,n_pos1,n_layout1,n_stripe1,n_issued1,n_acked1);
    ts_scatter disperse1(layout1,stripe1,f10,f11,f12);
    always @(posedge clk) begin
        tag1 <= n_tag1;
        src1 <= n_src1;
        pos1 <= n_pos1;
        layout1 <= n_layout1;
        stripe1 <= n_stripe1;
        issued1 <= n_issued1;
        acked1 <= n_acked1;
    end

    // Physical slot 2.
    reg [15:0] tag2;
    wire [15:0] n_tag2;
    reg src2;
    wire n_src2;
    reg [7:0] pos2;
    wire [7:0] n_pos2;
    reg [1:0] layout2;
    wire [1:0] n_layout2;
    reg [191:0] stripe2;
    wire [191:0] n_stripe2;
    reg [2:0] issued2;
    wire [2:0] n_issued2;
    reg [2:0] acked2;
    wire [2:0] n_acked2;
    wire q2, clear2, load2;
    wire [2:0] offer2, issue2, receipt2;
    wire [63:0] f20, f21, f22;
    wire [29:0] m2 = {tag2,src2,pos2,layout2,acked2};
    ts_quorum quorum2(acked2,q2);
    ts_route route2(2'd2,head,count,q2,issued2,tag2,flush,pop,tail,push,pick,take,ack,ack_slot,ack_tag,
                    offer2,issue2,receipt2,clear2,load2);
    ts_row slot2(tag2,src2,pos2,layout2,stripe2,issued2,acked2,issue2,receipt2,clear2,load2,
                 tag,turn,in_pos,layout,in_stripe,n_tag2,n_src2,n_pos2,n_layout2,n_stripe2,n_issued2,n_acked2);
    ts_scatter disperse2(layout2,stripe2,f20,f21,f22);
    always @(posedge clk) begin
        tag2 <= n_tag2;
        src2 <= n_src2;
        pos2 <= n_pos2;
        layout2 <= n_layout2;
        stripe2 <= n_stripe2;
        issued2 <= n_issued2;
        acked2 <= n_acked2;
    end

    // Physical slot 3.
    reg [15:0] tag3;
    wire [15:0] n_tag3;
    reg src3;
    wire n_src3;
    reg [7:0] pos3;
    wire [7:0] n_pos3;
    reg [1:0] layout3;
    wire [1:0] n_layout3;
    reg [191:0] stripe3;
    wire [191:0] n_stripe3;
    reg [2:0] issued3;
    wire [2:0] n_issued3;
    reg [2:0] acked3;
    wire [2:0] n_acked3;
    wire q3, clear3, load3;
    wire [2:0] offer3, issue3, receipt3;
    wire [63:0] f30, f31, f32;
    wire [29:0] m3 = {tag3,src3,pos3,layout3,acked3};
    ts_quorum quorum3(acked3,q3);
    ts_route route3(2'd3,head,count,q3,issued3,tag3,flush,pop,tail,push,pick,take,ack,ack_slot,ack_tag,
                    offer3,issue3,receipt3,clear3,load3);
    ts_row slot3(tag3,src3,pos3,layout3,stripe3,issued3,acked3,issue3,receipt3,clear3,load3,
                 tag,turn,in_pos,layout,in_stripe,n_tag3,n_src3,n_pos3,n_layout3,n_stripe3,n_issued3,n_acked3);
    ts_scatter disperse3(layout3,stripe3,f30,f31,f32);
    always @(posedge clk) begin
        tag3 <= n_tag3;
        src3 <= n_src3;
        pos3 <= n_pos3;
        layout3 <= n_layout3;
        stripe3 <= n_stripe3;
        issued3 <= n_issued3;
        acked3 <= n_acked3;
    end
    ts_pickq head_vote(head,q0,q1,q2,q3,hq);
    ts_cert certificate(head,cv,m0,m1,m2,m3,cert_tag,cert_src,cert_pos,cert_layout,cert_nodes);
    ts_node port0(pick[1:0],offer0[0],offer1[0],offer2[0],offer3[0],tag0,tag1,tag2,tag3,
                  f00,f10,f20,f30,node_valid[0],node_tag[15:0],node_data[63:0]);
    ts_node port1(pick[3:2],offer0[1],offer1[1],offer2[1],offer3[1],tag0,tag1,tag2,tag3,
                  f01,f11,f21,f31,node_valid[1],node_tag[31:16],node_data[127:64]);
    ts_node port2(pick[5:4],offer0[2],offer1[2],offer2[2],offer3[2],tag0,tag1,tag2,tag3,
                  f02,f12,f22,f32,node_valid[2],node_tag[47:32],node_data[191:128]);
endmodule
