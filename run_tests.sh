#!/usr/bin/env bash
# Copyright (c) 2021 ETH Zurich, University of Bologna
#
# Copyright and related rights are licensed under the Solderpad Hardware
# License, Version 0.51 (the "License"); you may not use this file except in
# compliance with the License.  You may obtain a copy of the License at
# http://solderpad.org/licenses/SHL-0.51. Unless required by applicable law
# or agreed to in writing, software, hardware and materials distributed under
# this License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
# CONDITIONS OF ANY KIND, either express or implied. See the License for the
# specific language governing permissions and limitations under the License.
# 
# Testing script for redundancy cells

set -e

[ ! -z "$VSIM" ] || VSIM=vsim

VSIM_LOGFILE=vsim.log

bender script vsim -t test -t rtl --vlog-arg="-svinputport=compat" -t deprecated > compile.tcl
echo "return 0" >> compile.tcl

$VSIM -c -do 'quit -code [source compile.tcl]' > vcom.log

rm -f $VSIM_LOGFILE

call_vsim() {
  if [ $1 == tb_ecc_sram ]; then
    echo "source test/ecc_sram_fault_injection.tcl; run -all" | $VSIM "$@" >> $VSIM_LOGFILE 2>&1
  else
    echo "run -all" | $VSIM "$@" >> $VSIM_LOGFILE 2>&1
  fi
  echo "  --> $@"
  tail -7 $VSIM_LOGFILE
  echo ""
  tail -1 vsim.log | grep "Errors: 0," > /dev/null
}

call_vsim tb_tmr_voter
call_vsim tb_tmr_voter_fail
call_vsim tb_tmr_voter_detect
call_vsim tb_tmr_word_voter
call_vsim tb_bitwise_tmr_voter
call_vsim tb_bitwise_tmr_voter_fail
for fixed in 0 1; do
  call_vsim tb_hmr_tmr_ctrl -GTMRFixed=$fixed -GSyncRegStates=0
  call_vsim tb_hmr_tmr_ctrl -GTMRFixed=$fixed -GSyncRegStates=1
done
call_vsim tb_ecc_sram -voptargs="+acc=nr"
# Read-modify-write cuts and bank latency, both ECC modes
for cuts in 0 1 2; do
  call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GNumRMWCuts=$cuts
  call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GNumRMWCuts=$cuts -GInputECC=1
done
call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GBankAccessLatency=2
call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GBankAccessLatency=2 -GInputECC=1
# Hardware zero-initialization after reset
call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GHwInitEnabled=1
call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GHwInitEnabled=1 -GInputECC=1
call_vsim tb_ecc_sram -voptargs="+acc=nr" -GNoReq=50000 -GHwInitEnabled=1 -GBankAccessLatency=2
call_vsim -GDataWidth=8 tb_ecc_secded
call_vsim -GDataWidth=16 tb_ecc_secded
call_vsim -GDataWidth=32 tb_ecc_secded
call_vsim -GDataWidth=64 tb_ecc_secded
for fixed in 0 1; do
  call_vsim tb_hmr_dmr_ctrl -GDMRFixed=$fixed -GSyncRegStates=0
  call_vsim tb_hmr_dmr_ctrl -GDMRFixed=$fixed -GSyncRegStates=1
done
call_vsim tb_ecc_scrubber
call_vsim tb_ecc_scrubber -GLatency=2
call_vsim tb_ecc_scrubber -GTmrHs=1
call_vsim tb_ecc_scrubber_state
call_vsim tb_ecc_scrubber_state -GTmrHs=1
call_vsim tb_voter_macros
call_vsim tb_rel_fifo
call_vsim tb_rel_edge_detect
call_vsim tb_resp_suppress
call_vsim tb_resp_suppress_tmr
call_vsim tb_hmr_unit_tmr
call_vsim tb_hmr_unit_tmr -GResynchLevel=1
