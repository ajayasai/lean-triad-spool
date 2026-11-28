module ts_scatter(
    input wire [1:0] layout,
    input wire [191:0] stripe,
    output wire [63:0] node0, node1, node2
);
    wire [63:0] u = stripe[191:128];
    wire [63:0] v = stripe[127:64];
    wire [63:0] w = stripe[63:0];
    assign node0 = layout == 1 ? w : layout == 2 ? v : u;
    assign node1 = layout == 1 ? u : layout == 2 ? w : v;
    assign node2 = layout == 1 ? v : layout == 2 ? u : w;
endmodule

module ts_gather(
    input wire [1:0] layout,
    input wire [2:0] present,
    input wire [63:0] node0, node1, node2,
    output wire [191:0] stripe,
    output wire [5:0] erase
);
    wire [63:0] u = layout == 1 ? node1 : layout == 2 ? node2 : node0;
    wire [63:0] v = layout == 1 ? node2 : layout == 2 ? node0 : node1;
    wire [63:0] w = layout == 1 ? node0 : layout == 2 ? node1 : node2;
    wire missing_u = !(layout == 1 ? present[1] : layout == 2 ? present[2] : present[0]);
    wire missing_v = !(layout == 1 ? present[2] : layout == 2 ? present[0] : present[1]);
    wire missing_w = !(layout == 1 ? present[0] : layout == 2 ? present[1] : present[2]);
    assign stripe = {u, v, w};
    assign erase = {{2{missing_w}}, {2{missing_v}}, {2{missing_u}}};
endmodule
