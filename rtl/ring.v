module ts_admit(
    input wire rst, input wire [1:0] head, input wire [2:0] count,
    input wire turn, hq, cr,
    output wire flush, cv, pop, ca, cb, output wire [1:0] tail
);
    wire space;
    assign flush = rst || count > 3'd4;
    assign cv = !flush && count != 3'd0 && hq;
    assign pop = cv && cr;
    assign space = !flush && (count < 3'd4 || pop);
    assign ca = space && !turn;
    assign cb = space && turn;
    assign tail = head + count[1:0];
endmodule

module ts_advance(
    input wire [1:0] head, input wire [2:0] count, input wire [15:0] tag,
    input wire [1:0] layout, input wire turn, input wire [7:0] pa, pb,
    input wire flush, pop, ca, cb, va, vb,
    output wire push, output wire [1:0] nh, output wire [2:0] nc,
    output wire [15:0] nt, output wire [1:0] nl,
    output wire nu, output wire [7:0] na, nb
);
    wire take_a = ca && va;
    wire take_b = cb && vb;
    assign push = !flush && (take_a || take_b);
    assign nh = flush ? 2'd0 : head + {1'b0,pop};
    assign nc = flush ? 3'd0 : count + {2'd0,push} - {2'd0,pop};
    assign nt = flush ? 16'd0 : tag + {15'd0,push};
    assign nl = flush ? 2'd0 : !push ? layout : layout >= 2'd2 ? 2'd0 : layout + 2'd1;
    assign nu = flush ? 1'b0 : turn ^ (ca || cb);
    assign na = flush ? 8'd0 : !take_a ? pa : pa >= 8'd129 ? 8'd0 : pa + 8'd1;
    assign nb = flush ? 8'd0 : !take_b ? pb : pb >= 8'd129 ? 8'd0 : pb + 8'd1;
endmodule
