module tb;
    reg clk = 0;
    reg rst;
    reg [139:0] cap_a;
    reg [139:0] cap_b;
    reg [1:0] live_ready;
    reg [1:0] live_retry;
    reg [5:0] pick;
    reg [2:0] take;
    reg [2:0] ack;
    reg [5:0] ack_slot;
    reg [47:0] ack_tag;
    reg commit_ready;
    reg [1:0] rd_layout;
    reg [2:0] rd_present;
    reg [191:0] rd_nodes;
    wire [3:0] acq_ready;
    wire [1:0] live_valid;
    wire [191:0] live_a;
    wire [191:0] live_b;
    wire [2:0] node_valid;
    wire [47:0] node_tag;
    wire [191:0] node_data;
    wire cv;
    wire [15:0] cert_tag;
    wire cert_src;
    wire [7:0] cert_pos;
    wire [1:0] cert_layout;
    wire [2:0] cert_nodes;
    wire rd_ok;
    wire [127:0] rd_data;
    triad_spool dut(.*);

    reg [548:0] stimulus;
    reg [792:0] expected;
    wire [792:0] actual = {acq_ready, live_valid, live_a, live_b, node_valid, node_tag,
        node_data, cv, cert_tag, cert_src, cert_pos, cert_layout, cert_nodes, rd_ok, rd_data};
    integer fd, fields, edges;
    initial begin
        fd = $fopen("vectors.txt", "r");
        if (!fd) $fatal(1, "cannot open vectors.txt");
        edges = 0;
        fields = $fscanf(fd, "%h %h", stimulus, expected);
        while (fields == 2) begin
            {rst, cap_a, cap_b, live_ready, live_retry, pick, take, ack, ack_slot, ack_tag,
                commit_ready, rd_layout, rd_present, rd_nodes} = stimulus;
            #1;
            if (actual !== expected)
                $fatal(1, "edge %0d stimulus=%h actual=%h expected=%h", edges, stimulus, actual, expected);
            clk = 1;
            #1; clk = 0; #1;
            edges = edges + 1;
            fields = $fscanf(fd, "%h %h", stimulus, expected);
        end
        if (!$feof(fd)) $fatal(1,"malformed stimulus");
        $display("Icarus matched all 793 output bits on %0d clock edges",edges);
        $finish;
    end
endmodule
