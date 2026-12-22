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
// Checks resp_suppress around a core setback:
//  - no response to a request from before the setback reaches the core
//  - each request granted to the core gets exactly one r_valid
//  - a request on the bus stays stable until it is granted (OBI)

module tb_resp_suppress #(
  parameter int unsigned NumOutstanding = 2,
  parameter int unsigned Latency        = 6   // bus response latency, at most 16
);

  logic clk = 1'b0, rst_n = 1'b0;
  logic setback, req, gnt, rvalid, req_b, gnt_b, rvalid_b, gnt_en;
  logic [31:0] addr, addr_b;
  int unsigned errors = 0;

  always #5ns clk = ~clk;

  resp_suppress #(
    .NumOutstanding ( NumOutstanding ),
    .AW             ( 32             ),
    .DW             ( 32             )
  ) i_dut (
    .clk_i          ( clk      ),
    .rst_ni         ( rst_n    ),
    .ctrl_setback_i ( setback  ),
    .req_i          ( req      ),
    .gnt_o          ( gnt      ),
    .r_valid_o      ( rvalid   ),
    .we_i           ( 1'b0     ),
    .addr_i         ( addr     ),
    .data_i         ( '0       ),
    .be_i           ( '0       ),
    .req_o          ( req_b    ),
    .gnt_i          ( gnt_b    ),
    .r_valid_i      ( rvalid_b ),
    .we_o           (          ),
    .addr_o         ( addr_b   ),
    .data_o         (          ),
    .be_o           (          ),
    .sync_reg_o     (          ),
    .sync_reg_i     ( '0       ),
    .fault_o        (          )
  );

  // Bus: grants while gnt_en is set, responds Latency cycles after the grant
  logic [15:0] resp_pipe;
  assign gnt_b    = req_b & gnt_en;
  assign rvalid_b = resp_pipe[Latency-1];
  always @(posedge clk) resp_pipe <= rst_n ? {resp_pipe[14:0], req_b & gnt_b} : '0;

  // The epoch counts setback cycles. Each bus request keeps the epoch of its grant.
  int epoch = 0, core_open = 0;
  int bus_epochs[$];
  always @(posedge clk) begin
    if (rst_n) begin
      if (setback) begin
        epoch     <= epoch + 1;
        core_open <= 0;
      end else begin
        core_open <= core_open + int'(req & gnt) - int'(rvalid);
      end
      if (req_b & gnt_b) bus_epochs.push_back(epoch);
      if (rvalid_b) begin
        if (rvalid && bus_epochs[0] != epoch) begin
          $error("[TB] response from epoch %0d reaches the core in epoch %0d", bus_epochs[0], epoch);
          errors++;
        end
        void'(bus_epochs.pop_front());
      end
    end
  end

  // OBI: a request without grant stays, with the same address
  logic req_q, gnt_q;
  logic [31:0] addr_q;
  always @(posedge clk) begin
    req_q  <= req_b;
    gnt_q  <= gnt_b;
    addr_q <= addr_b;
  end
  always @(negedge clk) begin
    if (rst_n && req_q && !gnt_q) begin
      if (!req_b) begin
        $error("[TB] bus request withdrawn");
        errors++;
      end else if (addr_b != addr_q) begin
        $error("[TB] bus address changed before the grant");
        errors++;
      end
    end
  end

  // The stimulus changes on the falling edge
  task automatic issue(input logic [31:0] a);
    @(negedge clk);
    req  = 1'b1;
    addr = a;
    while (!gnt) @(negedge clk);
    @(negedge clk);
    req = 1'b0;
  endtask

  task automatic pulse_setback();
    @(negedge clk);
    setback = 1'b1;
    @(negedge clk);
    setback = 1'b0;
  endtask

  task automatic drain(input string name);
    repeat (Latency + 14) @(negedge clk);
    if (core_open != 0) begin
      $error("[TB] %s: the core waits for %0d responses", name, core_open);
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
    @(negedge clk);

    // Two requests open at the setback
    issue(32'h10);
    issue(32'h14);
    pulse_setback();
    issue(32'h100);
    drain("two open requests");

    // A new request while the old response is not there yet
    issue(32'h20);
    pulse_setback();
    issue(32'h200);
    drain("request during the block");

    // Setback for 4 cycles with a request on the bus that has no grant
    @(negedge clk);
    gnt_en = 1'b0;
    req    = 1'b1;
    addr   = 32'h30;
    repeat (2) @(negedge clk);
    setback = 1'b1;
    @(negedge clk);
    req  = 1'b0;          // the core is in reset from here
    addr = 32'hdead;
    repeat (3) @(negedge clk);
    setback = 1'b0;
    repeat (2) @(negedge clk);
    gnt_en = 1'b1;
    issue(32'h300);
    drain("long setback");

    $display("[TB] %s: %0d errors", errors ? "FAIL" : "PASS", errors);
    $finish;
  end

endmodule
