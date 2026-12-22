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
// Forces an unused encoding into the voted state of every ecc_scrubber copy for
// one cycle. Checks that the FSM goes back to Idle and sets fault_o.

module tb_ecc_scrubber_state #(
  parameter bit TmrHs = 1'b0
);

  localparam int unsigned NumCopies = TmrHs ? 3 : 1;
  localparam logic [2:0]  Unused    = 3'd5;
  localparam logic [2:0]  Idle      = 3'd0;

  logic clk = 1'b0, rst_n = 1'b0;
  logic fault, force_state = 1'b0;
  int unsigned errors = 0, fault_cycles = 0;

  always #5ns clk = ~clk;

  ecc_scrubber #(
    .BankSize ( 16    ),
    .TmrHs    ( TmrHs )
  ) i_dut (
    .clk_i           ( clk   ),
    .rst_ni          ( rst_n ),
    .scrub_trigger_i ( 1'b0  ),   // the FSM stays in Idle by itself
    .bit_corrected_o (       ),
    .uncorrectable_o (       ),
    .intc_req_i      ( '0    ),
    .intc_gnt_o      (       ),
    .intc_we_i       ( '0    ),
    .intc_add_i      ( '0    ),
    .intc_wdata_i    ( '0    ),
    .intc_rdata_o    (       ),
    .bank_req_o      (       ),
    .bank_gnt_i      ( '1    ),
    .bank_we_o       (       ),
    .bank_add_o      (       ),
    .bank_wdata_o    (       ),
    .bank_rdata_i    ( '0    ),
    .ecc_out_o       (       ),
    .ecc_in_i        ( '0    ),
    .ecc_err_i       ( '0    ),
    .fault_o         ( fault )
  );

  // All copies at once, so that the voters cannot repair the state
  for (genvar i = 0; i < NumCopies; i++) begin : gen_force
    always @(force_state) begin
      if (force_state) force   i_dut.gen_tmr_parts[i].tmr_part.state_q_logic = Unused;
      else             release i_dut.gen_tmr_parts[i].tmr_part.state_q_logic;
    end
  end

  always @(posedge clk) if (rst_n && fault) fault_cycles++;

  initial begin
    repeat (3) @(negedge clk);
    rst_n = 1'b1;
    repeat (3) @(negedge clk);
    fault_cycles = 0;

    force_state = 1'b1;
    @(negedge clk);
    force_state = 1'b0;
    repeat (5) @(negedge clk);

    if (i_dut.gen_tmr_parts[0].tmr_part.state_q_logic != Idle) begin
      $error("[TB] state %0d 5 cycles after the unused encoding, expected Idle",
             i_dut.gen_tmr_parts[0].tmr_part.state_q_logic);
      errors++;
    end
    if (fault_cycles == 0) begin
      $error("[TB] no fault_o for the unused encoding");
      errors++;
    end
    $display("[TB] %s: %0d errors", errors ? "FAIL" : "PASS", errors);
    $finish;
  end

endmodule
