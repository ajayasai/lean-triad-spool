module ts_route(
    input wire [1:0] k, head, input wire [2:0] count, input wire q,
    input wire [2:0] issued, input wire [15:0] tag, input wire flush, pop,
    input wire [1:0] tail, input wire push,
    input wire [5:0] pick, input wire [2:0] take, ack,
    input wire [5:0] ack_slot, input wire [47:0] ack_tag,
    output wire [2:0] offer, issue, receipt, output wire clear, load
);
    wire [1:0] distance = k - head;
    wire open_row = !flush && count <= 3'd4 && {1'b0,distance} < count && !q;
    assign offer = open_row ? ~issued : 3'b0;
    genvar n;
    generate for (n=0; n<3; n=n+1) begin: node
        assign issue[n] = offer[n] && take[n] && pick[2*n+:2] == k;
        assign receipt[n] = open_row && ack[n] && ack_slot[2*n+:2] == k && ack_tag[16*n+:16] == tag;
    end endgenerate
    assign clear = flush || (pop && head == k);
    assign load = push && tail == k;
endmodule

module ts_node(
    input wire [1:0] idx, input wire c0,c1,c2,c3,
    input wire [15:0] t0,t1,t2,t3, input wire [63:0] d0,d1,d2,d3,
    output wire v, output wire [15:0] tag, output wire [63:0] data
);
    assign v = idx == 2'd0 ? c0 : idx == 2'd1 ? c1 : idx == 2'd2 ? c2 : c3;
    wire [15:0] chosen_tag = idx == 2'd0 ? t0 : idx == 2'd1 ? t1 : idx == 2'd2 ? t2 : t3;
    wire [63:0] fragment = idx == 2'd0 ? d0 : idx == 2'd1 ? d1 : idx == 2'd2 ? d2 : d3;
    assign tag = v ? chosen_tag : 16'b0;
    assign data = v ? fragment : 64'b0;
endmodule

module ts_pickq(input wire [1:0] idx, input wire q0,q1,q2,q3, output wire q);
    assign q = idx == 2'd0 ? q0 : idx == 2'd1 ? q1 : idx == 2'd2 ? q2 : q3;
endmodule

module ts_cert(input wire [1:0] idx, input wire cv, input wire [29:0] m0,m1,m2,m3,
    output wire [15:0] tag, output wire src, output wire [7:0] pos,
    output wire [1:0] layout, output wire [2:0] nodes);
    wire [29:0] metadata = idx == 2'd0 ? m0 : idx == 2'd1 ? m1 : idx == 2'd2 ? m2 : m3;
    assign {tag,src,pos,layout,nodes} = cv ? metadata : 30'b0;
endmodule
