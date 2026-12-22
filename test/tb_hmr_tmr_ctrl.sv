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
// Forces an unused encoding into the voted state of hmr_tmr_ctrl for one cycle.
// Checks that the FSM goes back to its reset state and sets fault_o.

`include "apb/typedef.svh"

module tb_hmr_tmr_ctrl #(
  parameter bit TMRFixed      = 1'b1,
  parameter bit SyncRegStates = 1'b0
);

  localparam logic [2:0] Unused     = 3'd7;
  localparam logic [2:0] ResetState = TMRFixed ? 3'd1 : 3'd0;   // TMR_RUN : NON_TMR

  `APB_TYPEDEF_ALL(apb, logic [31:0], logic [31:0], logic [3:0])

  logic clk = 1'b0, rst_n = 1'b0;
  logic fault;
  logic [10:0] sync_reg, sync_reg_forced;
  int unsigned errors = 0, fault_cycles = 0;

  always #5ns clk = ~clk;

  hmr_tmr_ctrl #(
    .TMRFixed      ( TMRFixed      ),
    .SyncRegStates ( SyncRegStates ),
    .apb_req_t     ( apb_req_t     ),
    .apb_resp_t    ( apb_resp_t    )
  ) i_dut (
    .clk_i                 ( clk                    ),
    .rst_ni                ( rst_n                  ),
    .apb_req_i             ( '0                     ),
    .apb_resp_o            (                        ),
    .tmr_enable_q_i        ( 1'b0                   ),
    .tmr_enable_qe_i       ( 1'b0                   ),
    .delay_resynch_q_i     ( 1'b0                   ),
    .delay_resynch_qe_i    ( 1'b0                   ),
    .setback_q_i           ( 1'b0                   ),
    .setback_qe_i          ( 1'b0                   ),
    .reload_setback_q_i    ( 1'b0                   ),
    .reload_setback_qe_i   ( 1'b0                   ),
    .rapid_recovery_q_i    ( 1'b0                   ),
    .rapid_recovery_qe_i   ( 1'b0                   ),
    .force_resynch_q_i     ( 1'b0                   ),
    .force_resynch_qe_i    ( 1'b0                   ),
    .setback_o             (                        ),
    .sw_resynch_req_o      (                        ),
    .sw_synch_req_o        (                        ),
    .grp_in_independent_o  (                        ),
    .rapid_recovery_en_o   (                        ),
    .tmr_incr_mismatches_o (                        ),
    .tmr_single_mismatch_i ( 1'b0                   ),
    .tmr_error_i           ( '0                     ),
    .tmr_failure_i         ( 1'b0                   ),
    .sp_store_is_zero      ( 1'b1                   ),
    .sp_store_will_be_zero ( 1'b0                   ),
    .fetch_en_i            ( 1'b1                   ),
    .cores_synch_i         ( 1'b0                   ),
    .recovery_request_o    (                        ),
    .recovery_finished_i   ( 1'b0                   ),
    .sync_reg_o            ( sync_reg               ),
    .sync_reg_i            ( {sync_reg, sync_reg}   ),   // the other copies agree
    .fault_o               ( fault                  )
  );

  always @(posedge clk) if (rst_n && fault) fault_cycles++;

  initial begin
    repeat (3) @(negedge clk);
    rst_n = 1'b1;
    repeat (3) @(negedge clk);
    if (i_dut.sync_reg_voted[2:0] != ResetState) begin
      $error("[TB] state %0d after reset, expected %0d", i_dut.sync_reg_voted[2:0], ResetState);
      errors++;
    end
    fault_cycles = 0;

    sync_reg_forced = {i_dut.sync_reg_voted[10:3], Unused};
    force i_dut.sync_reg_voted = sync_reg_forced;
    @(negedge clk);
    release i_dut.sync_reg_voted;
    repeat (5) @(negedge clk);

    if (i_dut.sync_reg_voted[2:0] != ResetState) begin
      $error("[TB] state %0d 5 cycles after the unused encoding, expected %0d",
             i_dut.sync_reg_voted[2:0], ResetState);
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
