// Copyright 2026 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License. You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.

// Author: Kai Berszin <kberszin@iis.ee.ethz.ch>
//
// Checks resp_suppress with SyncRegStates in a TMR group of 3 copies. One upset
// changes the latched address of copy 2, one sets the response counter of copy 1
// while nothing is open. Then a setback follows, with a new request while an old
// response is still open.
//  - the voters repair both copies and set fault_o
//  - all copies give the same outputs to the core and to the bus
//  - each copy gives each granted request exactly one r_valid

module tb_resp_suppress_tmr #(
  parameter bit SyncRegStates = 1'b1
);

  localparam int unsigned Latency   = 6;
  localparam int unsigned CntWidth  = 2;    // $clog2(NumOutstanding+1) for NumOutstanding = 2
  localparam int unsigned CtrlWidth = CntWidth + 2;
  localparam int unsigned SyncWidth = CtrlWidth + 1 + 32 + 32 + 4;

  logic clk = 1'b0, rst_n = 1'b0;
  logic setback, req, gnt_en;
  logic [31:0] addr;
  logic [2:0] gnt, rvalid, req_b, fault;
  logic [2:0][31:0] addr_b;
  logic [2:0][SyncWidth-1:0] sync_reg;
  logic gnt_b, rvalid_b, req_voted;
  int unsigned errors = 0, fault_cycles = 0;

  always #5ns clk = ~clk;

  for (genvar i = 0; i < 3; i++) begin : gen_copies
    resp_suppress #(
      .NumOutstanding ( 2             ),
      .AW             ( 32            ),
      .DW             ( 32            ),
      .SyncRegStates  ( SyncRegStates )
    ) i_dut (
      .clk_i          ( clk       ),
      .rst_ni         ( rst_n     ),
      .ctrl_setback_i ( setback   ),
      .req_i          ( req       ),
      .gnt_o          ( gnt[i]    ),
      .r_valid_o      ( rvalid[i] ),
      .we_i           ( 1'b0      ),
      .addr_i         ( addr      ),
      .data_i         ( '0        ),
      .be_i           ( '0        ),
      .req_o          ( req_b[i]  ),
      .gnt_i          ( gnt_b     ),
      .r_valid_i      ( rvalid_b  ),
      .we_o           (           ),
      .addr_o         ( addr_b[i] ),
      .data_o         (           ),
      .be_o           (           ),
      .sync_reg_o     ( sync_reg[i] ),
      .sync_reg_i     ( {sync_reg[(i+2)%3], sync_reg[(i+1)%3]} ),
      .fault_o        ( fault[i]  )
    );
  end

  // Bus: sees the majority of the 3 requests, grants while gnt_en is set and
  // responds Latency cycles after the grant, to all copies
  logic [15:0] resp_pipe;
  assign req_voted = (req_b[0] & req_b[1]) | (req_b[0] & req_b[2]) | (req_b[1] & req_b[2]);
  assign gnt_b     = req_voted & gnt_en;
  assign rvalid_b  = resp_pipe[Latency-1];
  always @(posedge clk) resp_pipe <= rst_n ? {resp_pipe[14:0], gnt_b} : '0;

  // Each copy: open requests as the core of that copy sees them
  int core_open [3] = '{0, 0, 0};
  always @(posedge clk) begin
    if (rst_n) begin
      if (|fault) fault_cycles++;
      for (int i = 0; i < 3; i++) begin
        if (setback) core_open[i] <= 0;
        else         core_open[i] <= core_open[i] + int'(req & gnt[i]) - int'(rvalid[i]);
      end
      if (gnt[1] != gnt[0] || gnt[2] != gnt[0] || rvalid[1] != rvalid[0] || rvalid[2] != rvalid[0]) begin
        $error("[TB] core outputs of the copies differ: gnt %b, r_valid %b", gnt, rvalid);
        errors++;
      end
      if (req_b[1] != req_b[0] || req_b[2] != req_b[0]) begin
        $error("[TB] bus requests of the copies differ: %b", req_b);
        errors++;
      end
    end
  end

  task automatic issue(input logic [31:0] a);
    @(negedge clk);
    req  = 1'b1;
    addr = a;
    while (!gnt[0]) @(negedge clk);
    @(negedge clk);
    req = 1'b0;
  endtask

  logic [CtrlWidth-1:0] ctrl_upset;
  logic [SyncWidth-CtrlWidth-1:0] req_upset;

  task automatic check_repaired(input string what);
    repeat (3) @(negedge clk);
    if (sync_reg[1] != sync_reg[0] || sync_reg[2] != sync_reg[0]) begin
      $error("[TB] %s is not repaired 3 cycles after the upset", what);
      errors++;
    end
  endtask

  initial begin
    setback = 1'b0;
    req     = 1'b0;
    addr    = '0;
    gnt_en  = 1'b1;
    repeat (3) @(negedge clk);
    rst_n = 1'b1;
    issue(32'h10);
    repeat (Latency + 4) @(negedge clk);

    // Upset in the latched request of copy 2
    req_upset = gen_copies[2].i_dut.req_ff;
    req_upset[40] = ~req_upset[40];
    force gen_copies[2].i_dut.req_ff = req_upset;
    @(negedge clk);
    release gen_copies[2].i_dut.req_ff;
    check_repaired("the latched request of copy 2");

    // Upset: the counter of copy 1 shows one open response, but nothing is open
    ctrl_upset = gen_copies[1].i_dut.ctrl_ff;
    ctrl_upset[CtrlWidth-1 -: CntWidth] = 2'd1;
    force gen_copies[1].i_dut.ctrl_ff = ctrl_upset;
    @(negedge clk);
    release gen_copies[1].i_dut.ctrl_ff;
    check_repaired("the counter of copy 1");

    // Setback with a new request while the old response is still open
    issue(32'h20);
    @(negedge clk);
    setback = 1'b1;
    @(negedge clk);
    setback = 1'b0;
    fork
      issue(32'h200);
      repeat (40) @(negedge clk);
    join_any
    disable fork;
    req = 1'b0;
    repeat (20) @(negedge clk);

    for (int i = 0; i < 3; i++) begin
      if (core_open[i] != 0) begin
        $error("[TB] the core of copy %0d waits for %0d responses", i, core_open[i]);
        errors++;
      end
    end
    if (SyncRegStates && fault_cycles == 0) begin
      $error("[TB] no fault_o for the upset");
      errors++;
    end
    $display("[TB] %s: %0d errors", errors ? "FAIL" : "PASS", errors);
    $finish;
  end

endmodule
