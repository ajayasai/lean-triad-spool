// Outstanding work for one row. A receipt is credited only for a prior issue.
module ts_row(
    input wire [15:0] tag, input wire src, input wire [7:0] pos,
    input wire [1:0] layout, input wire [191:0] stripe,
    input wire [2:0] issued, acked, issue, receipt,
    input wire clear, load,
    input wire [15:0] in_tag, input wire in_src, input wire [7:0] in_pos,
    input wire [1:0] in_layout, input wire [191:0] in_stripe,
    output wire [15:0] nt, output wire ns, output wire [7:0] np,
    output wire [1:0] nl, output wire [191:0] nw,
    output wire [2:0] ni, na
);
    assign {nt,ns,np,nl,nw} = load ? {in_tag,in_src,in_pos,in_layout,in_stripe} :
                               clear ? 219'b0 : {tag,src,pos,layout,stripe};
    assign ni = load || clear ? 3'b0 : issued | issue;
    assign na = load || clear ? 3'b0 : acked | (issued & receipt);
endmodule

module ts_quorum(input wire [2:0] acked, output wire quorum);
    wire [1:0] count = {1'b0,acked[0]} + {1'b0,acked[1]} + {1'b0,acked[2]};
    assign quorum = count >= 2'd2;
endmodule
