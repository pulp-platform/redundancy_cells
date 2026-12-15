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
// Edge detector for synchronous inputs: unlike common_cells edge_detect there is
// no synchronizer, so an edge appears in the cycle of the input change. The history
// is triplicated and voted: an upset in one copy cannot drop or invent an edge, the
// copy is repaired the cycle after, and fault_o reports it.

module rel_edge_detect #(
  parameter int unsigned Width      = 1,
  parameter logic [Width-1:0] ResetValue = '0,
  parameter bit          TmrHistory = 1'b1
) (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic [Width-1:0] d_i,
  output logic [Width-1:0] re_o,
  output logic [Width-1:0] fe_o,
  output logic             fault_o
);

  localparam int unsigned NumCopies = TmrHistory ? 3 : 1;

  // Identical copies: keep synthesis from merging them
  (* dont_touch = "true" *) logic [Width-1:0] hist_q[NumCopies];
  logic [Width-1:0] hist_v;

  for (genvar c = 0; c < NumCopies; c++) begin : gen_hist
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) hist_q[c] <= ResetValue;
      else         hist_q[c] <= d_i;
    end
  end

  if (TmrHistory) begin : gen_vote
    logic [2:0] err_cba;
    bitwise_TMR_voter #(
      .DataWidth ( Width )
    ) i_voter (
      .a_i         ( hist_q[0] ),
      .b_i         ( hist_q[1] ),
      .c_i         ( hist_q[2] ),
      .majority_o  ( hist_v    ),
      .error_o     (           ),
      .error_cba_o ( err_cba   )
    );
    assign fault_o = |err_cba;
  end else begin : gen_plain
    assign hist_v  = hist_q[0];
    assign fault_o = 1'b0;
  end

  assign re_o = d_i & ~hist_v;
  assign fe_o = ~d_i & hist_v;

endmodule
