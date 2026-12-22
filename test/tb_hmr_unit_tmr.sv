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
// Checks hmr_unit with 3 cores in one fixed TMR lockstep group. One core gives
// a different output for one cycle. Software never writes sp_store, so the
// resync stays pending.
//  - every copy of tmr_error_o and tmr_resynch_req_o is equal
//  - tmr_error_o is set
//  - tmr_resynch_req_o is a pulse of one cycle, or with ResynchLevel a level

`include "apb/typedef.svh"

module tb_hmr_unit_tmr #(
  parameter bit ResynchLevel = 1'b0
);

  localparam int unsigned NumCores = 3;
  localparam int unsigned Window   = 30;

  typedef struct packed { logic [31:0] data; } inputs_t;
  typedef struct packed { logic [31:0] data; } outputs_t;
  typedef struct packed { logic [31:0] data; } bus_outputs_t;
  `APB_TYPEDEF_ALL(apb, logic [31:0], logic [31:0], logic [3:0])

  logic clk = 1'b0, rst_n = 1'b0;
  outputs_t [NumCores-1:0] core_outputs;
  logic [2:0][NumCores-1:0] resynch_req;   // [copy][core]
  logic [2:0][0:0]          tmr_error;     // [copy][group]
  int unsigned errors = 0, resynch_cycles = 0, error_cycles = 0;

  always #5ns clk = ~clk;

  hmr_unit #(
    .NumCores           ( NumCores      ),
    .TMRFixed           ( 1'b1          ),
    .DMRSupported       ( 1'b0          ),
    .all_inputs_t       ( inputs_t      ),
    .nominal_outputs_t  ( outputs_t     ),
    .bus_outputs_t      ( bus_outputs_t ),
    .apb_req_t          ( apb_req_t     ),
    .apb_resp_t         ( apb_resp_t    ),
    .TmrResynchReqLevel ( ResynchLevel  )
  ) i_dut (
    .clk_i                  ( clk          ),
    .rst_ni                 ( rst_n        ),
    .apb_req_i              ( '0           ),
    .apb_resp_o             (              ),
    .tmr_failure_o          (              ),
    .tmr_error_o            ( tmr_error    ),
    .tmr_resynch_req_o      ( resynch_req  ),
    .tmr_sw_synch_req_o     (              ),
    .tmr_cores_synch_i      ( '0           ),
    .dmr_failure_o          (              ),
    .dmr_resynch_req_o      (              ),
    .dmr_sw_synch_req_o     (              ),
    .dmr_cores_synch_i      ( '0           ),
    .redundancy_enable_o    (              ),
    .ctrl_fault_o           (              ),
    .rapid_recovery_o       (              ),
    .core_backup_i          ( '0           ),
    .sys_bootaddress_i      ( '0           ),
    .sys_inputs_i           ( '0           ),
    .sys_nominal_outputs_o  (              ),
    .sys_bus_outputs_o      (              ),
    .sys_fetch_en_i         ( '1           ),
    .enable_bus_vote_i      ( '1           ),
    .core_bootaddress_o     (              ),
    .core_setback_o         (              ),
    .core_inputs_o          (              ),
    .core_nominal_outputs_i ( core_outputs ),
    .core_bus_outputs_i     ( '0           )
  );

  always @(posedge clk) begin
    if (rst_n) begin
      if (resynch_req[0][0]) resynch_cycles++;
      if (tmr_error[0])      error_cycles++;
      if (tmr_error[1] != tmr_error[0] || tmr_error[2] != tmr_error[0]) begin
        $error("[TB] copies of tmr_error_o differ: %b", tmr_error);
        errors++;
      end
      if (resynch_req[1] != resynch_req[0] || resynch_req[2] != resynch_req[0]) begin
        $error("[TB] copies of tmr_resynch_req_o differ: %b", resynch_req);
        errors++;
      end
    end
  end

  initial begin
    core_outputs = '0;
    repeat (5) @(negedge clk);
    rst_n = 1'b1;
    repeat (5) @(negedge clk);
    core_outputs[1].data = 32'h1;   // core 1 disagrees for one cycle
    @(negedge clk);
    core_outputs = '0;
    repeat (Window) @(negedge clk);

    if (error_cycles == 0) begin
      $error("[TB] no tmr_error_o after the mismatch");
      errors++;
    end
    if (ResynchLevel ? resynch_cycles < Window - 5 : resynch_cycles != 1) begin
      $error("[TB] tmr_resynch_req_o high for %0d cycles, expected %s", resynch_cycles,
             ResynchLevel ? "a level" : "one cycle");
      errors++;
    end
    $display("[TB] %s: %0d errors (resynch request high for %0d cycles)",
             errors ? "FAIL" : "PASS", errors, resynch_cycles);
    $finish;
  end

endmodule
