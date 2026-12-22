// Copyright 2023 ETH Zurich and University of Bologna.
// Copyright and related rights are licensed under the Solderpad Hardware
// License, Version 0.51 (the "License"); you may not use this file except in
// compliance with the License.  You may obtain a copy of the License at
// http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
// or agreed to in writing, software, hardware and materials distributed under
// this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
// CONDITIONS OF ANY KIND, either express or implied. See the License for the
// specific language governing permissions and limitations under the License.
//
// Suppress the r_valid if set back

`include "common_cells/registers.svh"

module resp_suppress #(
  parameter int unsigned NumOutstanding = 2,
  parameter int unsigned AW = 32,
  parameter int unsigned DW = 32,
  /// Vote the state with the other 2 copies (sync_reg_i) and repair it
  parameter bit          SyncRegStates = 1'b0,
  localparam int unsigned CntWidth  = $clog2(NumOutstanding+1),
  localparam int unsigned CtrlWidth = CntWidth + 2,
  localparam int unsigned ReqWidth  = 1 + AW + DW + DW/8,
  localparam int unsigned SyncWidth = CtrlWidth + ReqWidth
) (
  input  logic clk_i,
  input  logic rst_ni,

  input  logic            ctrl_setback_i,

  input  logic            req_i,
  output logic            gnt_o,
  output logic            r_valid_o,
  input  logic            we_i,
  input  logic [AW  -1:0] addr_i,
  input  logic [DW  -1:0] data_i,
  input  logic [DW/8-1:0] be_i,

  output logic            req_o,
  input  logic            gnt_i,
  input  logic            r_valid_i,
  output logic            we_o,
  output logic [AW  -1:0] addr_o,
  output logic [DW  -1:0] data_o,
  output logic [DW/8-1:0] be_o,

  output logic      [SyncWidth-1:0] sync_reg_o,
  /// Tie to '0 if SyncRegStates is 0
  input  logic [1:0][SyncWidth-1:0] sync_reg_i,
  output logic                      fault_o
);

  logic [CntWidth-1:0] outstanding_d, outstanding_q;
  logic block_d, block_q;
  logic latent_req_d, latent_req_q;
  logic we_d, we_q;
  logic [AW  -1:0] addr_d, addr_q;
  logic [DW  -1:0] data_d, data_q;
  logic [DW/8-1:0] be_d, be_q;

  assign outstanding_d = outstanding_q + (req_o & gnt_i ? 1 : 0) - (r_valid_i ? 1 : 0);

  assign r_valid_o = block_q || latent_req_q ? 1'b0 : r_valid_i;
  // While blocking, new requests stall: a response to them would be suppressed
  assign gnt_o = latent_req_q || block_q ? 1'b0 : gnt_i;

  assign req_o = latent_req_q | (req_i & ~block_q);
  assign we_o = latent_req_q ? we_q : we_i;
  assign addr_o = latent_req_q ? addr_q : addr_i;
  assign data_o = latent_req_q ? data_q : data_i;
  assign be_o = latent_req_q ? be_q : be_i;

  always_comb begin
    block_d = block_q;
    latent_req_d = latent_req_q & ~gnt_i;
    we_d = we_q;
    addr_d = addr_q;
    data_d = data_q;
    be_d = be_q;
    if (ctrl_setback_i) begin
      block_d = 1'b1;
      // Keep an ungranted request on the bus; a held setback must not replace it
      if (!latent_req_q) begin
        latent_req_d = req_o & ~gnt_i;
        we_d = we_i;
        addr_d = addr_i;
        data_d = data_i;
        be_d = be_i;
      end
    end else if (outstanding_q == 0 && !latent_req_q) begin
      block_d = 1'b0;
    end
  end

  logic                 capture;
  logic [CtrlWidth-1:0] ctrl_d, ctrl_ff, ctrl_voted;
  logic [ReqWidth-1:0]  req_d, req_ff, req_voted;
  logic                 ctrl_fault, req_fault;

  assign capture = ctrl_setback_i & ~latent_req_q;
  assign ctrl_d  = {outstanding_d, block_d, latent_req_d};
  assign req_d   = {we_d, addr_d, data_d, be_d};

  `FF(ctrl_ff, ctrl_d, '0, clk_i, rst_ni)
  // Load only on a capture or a repair, so that synthesis can gate the clock
  `FFL(req_ff, req_d, capture | req_fault, '0, clk_i, rst_ni)

  assign sync_reg_o = {ctrl_ff, req_ff};

  if (SyncRegStates) begin : gen_vote_state
    // The registers load the voted state, thus the next clock repairs a copy
    bitwise_TMR_voter_fail #(
      .DataWidth ( CtrlWidth ),
      .VoterType ( 1         )
    ) i_ctrl_voter (
      .a_i              ( ctrl_ff                            ),
      .b_i              ( sync_reg_i[0][SyncWidth-1-:CtrlWidth] ),
      .c_i              ( sync_reg_i[1][SyncWidth-1-:CtrlWidth] ),
      .majority_o       ( ctrl_voted                         ),
      .fault_detected_o ( ctrl_fault                         )
    );
    bitwise_TMR_voter_fail #(
      .DataWidth ( ReqWidth ),
      .VoterType ( 1        )
    ) i_req_voter (
      .a_i              ( req_ff                    ),
      .b_i              ( sync_reg_i[0][ReqWidth-1:0] ),
      .c_i              ( sync_reg_i[1][ReqWidth-1:0] ),
      .majority_o       ( req_voted                 ),
      .fault_detected_o ( req_fault                 )
    );
  end else begin : gen_no_vote_state
    assign ctrl_voted = ctrl_ff;
    assign req_voted  = req_ff;
    assign ctrl_fault = 1'b0;
    assign req_fault  = 1'b0;
  end

  assign fault_o = ctrl_fault | req_fault;
  assign {outstanding_q, block_q, latent_req_q} = ctrl_voted;
  assign {we_q, addr_q, data_q, be_q}           = req_voted;

endmodule
