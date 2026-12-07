import Out.Flow

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace Out
variable [SailChoice]

open ConcurrencyInterfaceV1

namespace Functions

open write_kind
open trans_kind
open regfp
open read_kind
open proc_mode
open option
open niafp
open instruction_kind
open exception
open diafp
open cache_op_kind
open barrier_kind
open a64_barrier_type
open a64_barrier_domain
open Register

def undefined_vex_prefixes (_ : Unit) : SailM (BitVec 24) := do
  (undefined_bitvector 24)

def Mk_vex_prefixes (v : (BitVec 24)) : (BitVec 24) :=
  v

def _get_vex_prefixes_bits (v : (BitVec 24)) : (BitVec 24) :=
  (Sail.BitVec.extractLsb v (24 -i 1) 0)

def _update_vex_prefixes_bits (v : (BitVec 24)) (x : (BitVec 24)) : (BitVec 24) :=
  (Sail.BitVec.updateSubrange v (24 -i 1) 0 x)

def _update_call_gate_descriptor_attributesbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_call_gate_descriptorbits_bits (v : (BitVec 128)) (x : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v (128 -i 1) 0 x)

def _update_code_segment_descriptor_attributesbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_code_segment_descriptorbits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_cr0bits_bits (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v (32 -i 1) 0 x)

def _update_cr3bits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_cr4bits_bits (v : (BitVec 33)) (x : (BitVec 33)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v (33 -i 1) 0 x)

def _update_cr8bits_bits (v : (BitVec 4)) (x : (BitVec 4)) : (BitVec 4) :=
  (Sail.BitVec.updateSubrange v (4 -i 1) 0 x)

def _update_data_segment_descriptor_attributesbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_data_segment_descriptorbits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_evex_byte1_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_evex_byte2_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_evex_byte3_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_evex_prefixes_bits (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v (32 -i 1) 0 x)

def _update_gdtr_idtrbits_bits (v : (BitVec 80)) (x : (BitVec 80)) : (BitVec 80) :=
  (Sail.BitVec.updateSubrange v (80 -i 1) 0 x)

def _update_hidden_segment_registerbits_bits (v : (BitVec 112)) (x : (BitVec 112)) : (BitVec 112) :=
  (Sail.BitVec.updateSubrange v (112 -i 1) 0 x)

def _update_ia32_eferbits_bits (v : (BitVec 12)) (x : (BitVec 12)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v (12 -i 1) 0 x)

def _update_ia32e_page_tablesbits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pde_2mb_pagebits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pde_pg_tablebits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pdpte_1gb_pagebits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pdpte_pg_dirbits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pml4ebits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_ia32e_pte_4k_pagebits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_interrupt_trap_gate_descriptorbits_bits (v : (BitVec 128)) (x : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v (128 -i 1) 0 x)

def _update_modr_m_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_prefixes_bits (v : (BitVec 52)) (x : (BitVec 52)) : (BitVec 52) :=
  (Sail.BitVec.updateSubrange v (52 -i 1) 0 x)

def _update_rflagsbits_bits (v : (BitVec 32)) (x : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v (32 -i 1) 0 x)

def _update_segment_selectorbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_sib_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_system_segment_descriptor_attributesbits_bits (v : (BitVec 16)) (x : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v (16 -i 1) 0 x)

def _update_system_segment_descriptorbits_bits (v : (BitVec 128)) (x : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v (128 -i 1) 0 x)

def _update_vex2_byte1_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_vex3_byte1_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_vex3_byte2_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_xcr0bits_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _set_vex_prefixes_bits (r_ref : (RegisterRef (BitVec 24))) (v : (BitVec 24)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex_prefixes_bits r v)

def _get_call_gate_descriptor_attributesbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_call_gate_descriptorbits_bits (v : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.extractLsb v (128 -i 1) 0)

def _get_code_segment_descriptor_attributesbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_code_segment_descriptorbits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_cr0bits_bits (v : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v (32 -i 1) 0)

def _get_cr3bits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_cr4bits_bits (v : (BitVec 33)) : (BitVec 33) :=
  (Sail.BitVec.extractLsb v (33 -i 1) 0)

def _get_cr8bits_bits (v : (BitVec 4)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v (4 -i 1) 0)

def _get_data_segment_descriptor_attributesbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_data_segment_descriptorbits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_evex_byte1_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_evex_byte2_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_evex_byte3_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_evex_prefixes_bits (v : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v (32 -i 1) 0)

def _get_gdtr_idtrbits_bits (v : (BitVec 80)) : (BitVec 80) :=
  (Sail.BitVec.extractLsb v (80 -i 1) 0)

def _get_hidden_segment_registerbits_bits (v : (BitVec 112)) : (BitVec 112) :=
  (Sail.BitVec.extractLsb v (112 -i 1) 0)

def _get_ia32_eferbits_bits (v : (BitVec 12)) : (BitVec 12) :=
  (Sail.BitVec.extractLsb v (12 -i 1) 0)

def _get_ia32e_page_tablesbits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pde_2mb_pagebits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pde_pg_tablebits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pdpte_1gb_pagebits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pdpte_pg_dirbits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pml4ebits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_ia32e_pte_4k_pagebits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _get_interrupt_trap_gate_descriptor_attributesbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_interrupt_trap_gate_descriptorbits_bits (v : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.extractLsb v (128 -i 1) 0)

def _get_modr_m_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_prefixes_bits (v : (BitVec 52)) : (BitVec 52) :=
  (Sail.BitVec.extractLsb v (52 -i 1) 0)

def _get_rflagsbits_bits (v : (BitVec 32)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v (32 -i 1) 0)

def _get_segment_selectorbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_sib_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_system_segment_descriptor_attributesbits_bits (v : (BitVec 16)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v (16 -i 1) 0)

def _get_system_segment_descriptorbits_bits (v : (BitVec 128)) : (BitVec 128) :=
  (Sail.BitVec.extractLsb v (128 -i 1) 0)

def _get_vex2_byte1_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_vex3_byte1_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_vex3_byte2_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_xcr0bits_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _set_call_gate_descriptor_attributesbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_bits r v)

def _set_call_gate_descriptorbits_bits (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 128)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_bits r v)

def _set_code_segment_descriptor_attributesbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_bits r v)

def _set_code_segment_descriptorbits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_bits r v)

def _set_cr0bits_bits (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_bits r v)

def _set_cr3bits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_bits r v)

def _set_cr4bits_bits (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 33)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_bits r v)

def _set_cr8bits_bits (r_ref : (RegisterRef (BitVec 4))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr8bits_bits r v)

def _set_data_segment_descriptor_attributesbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_bits r v)

def _set_data_segment_descriptorbits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_bits r v)

def _set_evex_byte1_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_bits r v)

def _set_evex_byte2_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte2_bits r v)

def _set_evex_byte3_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_bits r v)

def _set_evex_prefixes_bits (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_prefixes_bits r v)

def _set_gdtr_idtrbits_bits (r_ref : (RegisterRef (BitVec 80))) (v : (BitVec 80)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_gdtr_idtrbits_bits r v)

def _set_hidden_segment_registerbits_bits (r_ref : (RegisterRef (BitVec 112))) (v : (BitVec 112)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_hidden_segment_registerbits_bits r v)

def _set_ia32_eferbits_bits (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 12)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_bits r v)

def _set_ia32e_page_tablesbits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_bits r v)

def _set_ia32e_pde_2mb_pagebits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_bits r v)

def _set_ia32e_pde_pg_tablebits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_bits r v)

def _set_ia32e_pdpte_1gb_pagebits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_bits r v)

def _set_ia32e_pdpte_pg_dirbits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_bits r v)

def _set_ia32e_pml4ebits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_bits r v)

def _set_ia32e_pte_4k_pagebits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_bits r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_bits r v)

def _set_interrupt_trap_gate_descriptorbits_bits (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 128)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_bits r v)

def _set_modr_m_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modr_m_bits r v)

def _set_prefixes_bits (r_ref : (RegisterRef (BitVec 52))) (v : (BitVec 52)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_prefixes_bits r v)

def _set_rflagsbits_bits (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_bits r v)

def _set_segment_selectorbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_segment_selectorbits_bits r v)

def _set_sib_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_sib_bits r v)

def _set_system_segment_descriptor_attributesbits_bits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_bits r v)

def _set_system_segment_descriptorbits_bits (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 128)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_bits r v)

def _set_vex2_byte1_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex2_byte1_bits r v)

def _set_vex3_byte1_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte1_bits r v)

def _set_vex3_byte2_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte2_bits r v)

def _set_xcr0bits_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_bits r v)

def _get_vex_prefixes_byte0 (v : (BitVec 24)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)

def _update_vex_prefixes_byte0 (v : (BitVec 24)) (x : (BitVec 8)) : (BitVec 24) :=
  (Sail.BitVec.updateSubrange v 7 0 x)

def _update_evex_prefixes_byte0 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 0 x)

def _set_vex_prefixes_byte0 (r_ref : (RegisterRef (BitVec 24))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex_prefixes_byte0 r v)

def _get_evex_prefixes_byte0 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 7 0)

def _set_evex_prefixes_byte0 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_prefixes_byte0 r v)

def _get_vex_prefixes_byte1 (v : (BitVec 24)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 15 8)

def _update_vex_prefixes_byte1 (v : (BitVec 24)) (x : (BitVec 8)) : (BitVec 24) :=
  (Sail.BitVec.updateSubrange v 15 8 x)

def _update_evex_prefixes_byte1 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 8 x)

def _set_vex_prefixes_byte1 (r_ref : (RegisterRef (BitVec 24))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex_prefixes_byte1 r v)

def _get_evex_prefixes_byte1 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 15 8)

def _set_evex_prefixes_byte1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_prefixes_byte1 r v)

def _get_vex_prefixes_byte2 (v : (BitVec 24)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 23 16)

def _update_vex_prefixes_byte2 (v : (BitVec 24)) (x : (BitVec 8)) : (BitVec 24) :=
  (Sail.BitVec.updateSubrange v 23 16 x)

def _update_evex_prefixes_byte2 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 23 16 x)

def _set_vex_prefixes_byte2 (r_ref : (RegisterRef (BitVec 24))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex_prefixes_byte2 r v)

def _get_evex_prefixes_byte2 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 23 16)

def _set_evex_prefixes_byte2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_prefixes_byte2 r v)

def vex_prefixes_byte0_p (vex_prefixes : (BitVec 24)) : Bool :=
  let byte0 : (BitVec 8) := (_get_vex_prefixes_byte0 vex_prefixes)
  ((byte0 == 0xC5#8) || (byte0 == 0xC4#8))

def undefined_vex2_byte1 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_vex2_byte1 (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_vex2_byte1_l (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_vex2_byte1_l (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_code_segment_descriptor_attributesbits_l (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_code_segment_descriptorbits_l (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)

def _update_data_segment_descriptor_attributesbits_l (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_data_segment_descriptorbits_l (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 53 53 x)

def _update_vex3_byte2_l (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_vex2_byte1_l (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex2_byte1_l r v)

def _get_code_segment_descriptor_attributesbits_l (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_code_segment_descriptorbits_l (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)

def _get_data_segment_descriptor_attributesbits_l (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_data_segment_descriptorbits_l (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 53 53)

def _get_vex3_byte2_l (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_code_segment_descriptor_attributesbits_l (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_l r v)

def _set_code_segment_descriptorbits_l (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_l r v)

def _set_data_segment_descriptor_attributesbits_l (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_l r v)

def _set_data_segment_descriptorbits_l (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_l r v)

def _set_vex3_byte2_l (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte2_l r v)

def _get_vex2_byte1_pp (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _update_vex2_byte1_pp (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _update_evex_byte2_pp (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _update_vex3_byte2_pp (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _set_vex2_byte1_pp (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex2_byte1_pp r v)

def _get_evex_byte2_pp (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _get_vex3_byte2_pp (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 1 0)

def _set_evex_byte2_pp (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte2_pp r v)

def _set_vex3_byte2_pp (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte2_pp r v)

def _get_vex2_byte1_r (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_vex2_byte1_r (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_code_segment_descriptor_attributesbits_r (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_code_segment_descriptorbits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 41 41 x)

def _update_evex_byte1_r (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_page_tablesbits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pde_2mb_pagebits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pde_pg_tablebits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pdpte_1gb_pagebits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pdpte_pg_dirbits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pml4ebits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_ia32e_pte_4k_pagebits_r (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_vex3_byte1_r (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_vex2_byte1_r (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex2_byte1_r r v)

def _get_code_segment_descriptor_attributesbits_r (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_code_segment_descriptorbits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 41 41)

def _get_evex_byte1_r (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_ia32e_page_tablesbits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pde_2mb_pagebits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pde_pg_tablebits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pdpte_1gb_pagebits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pdpte_pg_dirbits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pml4ebits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_ia32e_pte_4k_pagebits_r (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_vex3_byte1_r (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_code_segment_descriptor_attributesbits_r (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_r r v)

def _set_code_segment_descriptorbits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_r r v)

def _set_evex_byte1_r (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_r r v)

def _set_ia32e_page_tablesbits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_r r v)

def _set_ia32e_pde_2mb_pagebits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_r r v)

def _set_ia32e_pde_pg_tablebits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_r r v)

def _set_ia32e_pdpte_1gb_pagebits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_r r v)

def _set_ia32e_pdpte_pg_dirbits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_r r v)

def _set_ia32e_pml4ebits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_r r v)

def _set_ia32e_pte_4k_pagebits_r (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_r r v)

def _set_vex3_byte1_r (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte1_r r v)

def _get_vex2_byte1_vvvv (v : (BitVec 8)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 6 3)

def _update_vex2_byte1_vvvv (v : (BitVec 8)) (x : (BitVec 4)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 3 x)

def _update_evex_byte2_vvvv (v : (BitVec 8)) (x : (BitVec 4)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 3 x)

def _update_vex3_byte2_vvvv (v : (BitVec 8)) (x : (BitVec 4)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 3 x)

def _set_vex2_byte1_vvvv (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex2_byte1_vvvv r v)

def _get_evex_byte2_vvvv (v : (BitVec 8)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 6 3)

def _get_vex3_byte2_vvvv (v : (BitVec 8)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 6 3)

def _set_evex_byte2_vvvv (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte2_vvvv r v)

def _set_vex3_byte2_vvvv (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte2_vvvv r v)

def undefined_vex3_byte1 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_vex3_byte1 (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_vex3_byte1_b (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_vex3_byte1_b (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_evex_byte1_b (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_evex_byte3_b (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_vex3_byte1_b (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte1_b r v)

def _get_evex_byte1_b (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_evex_byte3_b (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _set_evex_byte1_b (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_b r v)

def _set_evex_byte3_b (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_b r v)

def _get_vex3_byte1_m_mmmm (v : (BitVec 8)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 4 0)

def _update_vex3_byte1_m_mmmm (v : (BitVec 8)) (x : (BitVec 5)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 4 0 x)

def _set_vex3_byte1_m_mmmm (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte1_m_mmmm r v)

def _get_vex3_byte1_x (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_vex3_byte1_x (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_evex_byte1_x (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_vex3_byte1_x (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte1_x r v)

def _get_evex_byte1_x (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _set_evex_byte1_x (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_x r v)

def undefined_vex3_byte2 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_vex3_byte2 (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_vex3_byte2_w (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_vex3_byte2_w (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_data_segment_descriptor_attributesbits_w (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_data_segment_descriptorbits_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 41 41 x)

def _update_evex_byte2_w (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_vex3_byte2_w (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_vex3_byte2_w r v)

def _get_data_segment_descriptor_attributesbits_w (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_data_segment_descriptorbits_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 41 41)

def _get_evex_byte2_w (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_data_segment_descriptor_attributesbits_w (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_w r v)

def _set_data_segment_descriptorbits_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_w r v)

def _set_evex_byte2_w (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte2_w r v)

def vex_prefixes_map_p (bytes : (BitVec 16)) (vex_prefixes : (BitVec 24)) : Bool :=
  let byte0 : (BitVec 8) := (_get_vex_prefixes_byte0 vex_prefixes)
  let byte1 : (BitVec 8) := (_get_vex_prefixes_byte1 vex_prefixes)
  (let v_0 := bytes
  if ((eq_bits_nat v_0 15) : Bool)
  then
    ((byte0 == 0xC5#8) || ((byte0 == 0xC4#8) && ((_get_vex3_byte1_m_mmmm (Mk_vex3_byte1 byte1)) == 0b00001#5)))
  else
    ((byte0 == 0xC4#8) && (if ((bytes == 0x0F38#16) : Bool)
      then ((_get_vex3_byte1_m_mmmm (Mk_vex3_byte1 byte1)) == 0b00010#5)
      else ((_get_vex3_byte1_m_mmmm (Mk_vex3_byte1 byte1)) == 0b00011#5))) : Bool)

def vex_get_vvvv (vex_prefixes : (BitVec 24)) : SailM (BitVec 4) := do
  let v_1 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_1 197) : Bool)
  then (pure (_get_vex2_byte1_vvvv (Mk_vex2_byte1 (_get_vex_prefixes_byte1 vex_prefixes))))
  else
    (do
      if ((eq_bits_nat v_1 196) : Bool)
      then (pure (_get_vex3_byte2_vvvv (Mk_vex3_byte2 (_get_vex_prefixes_byte2 vex_prefixes))))
      else sailThrow ((Emsg "Impossible case reached in function: VEX->VVVV")))

def vex_get_l (vex_prefixes : (BitVec 24)) : SailM (BitVec 1) := do
  let v_3 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_3 197) : Bool)
  then (pure (_get_vex2_byte1_l (Mk_vex2_byte1 (_get_vex_prefixes_byte1 vex_prefixes))))
  else
    (do
      if ((eq_bits_nat v_3 196) : Bool)
      then (pure (_get_vex3_byte2_l (Mk_vex3_byte2 (_get_vex_prefixes_byte2 vex_prefixes))))
      else sailThrow ((Emsg "Impossible case reached in function: VEX->L")))

def vex_get_pp (vex_prefixes : (BitVec 24)) : SailM (BitVec 2) := do
  let v_5 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_5 197) : Bool)
  then (pure (_get_vex2_byte1_pp (Mk_vex2_byte1 (_get_vex_prefixes_byte1 vex_prefixes))))
  else
    (do
      if ((eq_bits_nat v_5 196) : Bool)
      then (pure (_get_vex3_byte2_pp (Mk_vex3_byte2 (_get_vex_prefixes_byte2 vex_prefixes))))
      else sailThrow ((Emsg "Impossible case reached in function: VEX->PP")))

def vex_get_r (vex_prefixes : (BitVec 24)) : SailM (BitVec 1) := do
  let v_7 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_7 197) : Bool)
  then (pure (_get_vex2_byte1_r (Mk_vex2_byte1 (_get_vex_prefixes_byte1 vex_prefixes))))
  else
    (do
      if ((eq_bits_nat v_7 196) : Bool)
      then (pure (_get_vex3_byte1_r (Mk_vex3_byte1 (_get_vex_prefixes_byte1 vex_prefixes))))
      else sailThrow ((Emsg "Impossible case reached in function: VEX->R")))

def vex_get_w (vex_prefixes : (BitVec 24)) : (BitVec 1) :=
  (let v_9 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_9 196) : Bool)
  then (_get_vex3_byte2_w (Mk_vex3_byte2 (_get_vex_prefixes_byte2 vex_prefixes)))
  else 0#1 : (BitVec 1))

def vex_get_x (vex_prefixes : (BitVec 24)) : (BitVec 1) :=
  (let v_10 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_10 196) : Bool)
  then (_get_vex3_byte1_x (Mk_vex3_byte1 (_get_vex_prefixes_byte1 vex_prefixes)))
  else 1#1 : (BitVec 1))

def vex_get_b (vex_prefixes : (BitVec 24)) : (BitVec 1) :=
  (let v_11 := (_get_vex_prefixes_byte0 vex_prefixes)
  if ((eq_bits_nat v_11 196) : Bool)
  then (_get_vex3_byte1_b (Mk_vex3_byte1 (_get_vex_prefixes_byte1 vex_prefixes)))
  else 1#1 : (BitVec 1))

def undefined_evex_prefixes (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_evex_prefixes (v : (BitVec 32)) : (BitVec 32) :=
  v

def _get_evex_prefixes_byte3 (v : (BitVec 32)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 31 24)

def _update_evex_prefixes_byte3 (v : (BitVec 32)) (x : (BitVec 8)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 24 x)

def _set_evex_prefixes_byte3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_prefixes_byte3 r v)

def undefined_evex_byte1 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_evex_byte1 (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_evex_byte1_mmm (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_evex_byte1_mmm (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_evex_byte1_mmm (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_mmm r v)

def _get_evex_byte1_r_prime (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_evex_byte1_r_prime (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_evex_byte1_r_prime (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_r_prime r v)

def _get_evex_byte1_res (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_evex_byte1_res (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_evex_byte2_res (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_evex_byte1_res (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte1_res r v)

def _get_evex_byte2_res (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_evex_byte2_res (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte2_res r v)

def undefined_evex_byte2 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_evex_byte2 (v : (BitVec 8)) : (BitVec 8) :=
  v

def undefined_evex_byte3 (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_evex_byte3 (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_evex_byte3_aaa (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_evex_byte3_aaa (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_evex_byte3_aaa (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_aaa r v)

def _get_evex_byte3_v_prime (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_evex_byte3_v_prime (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_evex_byte3_v_prime (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_v_prime r v)

def _get_evex_byte3_vl_rc (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 6 5)

def _update_evex_byte3_vl_rc (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 6 5 x)

def _set_evex_byte3_vl_rc (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_vl_rc r v)

def _get_evex_byte3_z (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_evex_byte3_z (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_evex_byte3_z (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_evex_byte3_z r v)

def evex_get_aaa (evex_prefixes : (BitVec 32)) : (BitVec 3) :=
  (_get_evex_byte3_aaa (Mk_evex_byte3 (_get_evex_prefixes_byte3 evex_prefixes)))

def evex_get_z (evex_prefixes : (BitVec 32)) : (BitVec 1) :=
  (_get_evex_byte3_z (Mk_evex_byte3 (_get_evex_prefixes_byte3 evex_prefixes)))

def evex_get_vvvv (evex_prefixes : (BitVec 32)) : (BitVec 4) :=
  (_get_evex_byte2_vvvv (Mk_evex_byte2 (_get_evex_prefixes_byte2 evex_prefixes)))

def evex_get_v_prime (evex_prefixes : (BitVec 32)) : (BitVec 1) :=
  (_get_evex_byte3_v_prime (Mk_evex_byte3 (_get_evex_prefixes_byte3 evex_prefixes)))

def evex_get_vl_rc (evex_prefixes : (BitVec 32)) : (BitVec 2) :=
  (_get_evex_byte3_vl_rc (Mk_evex_byte3 (_get_evex_prefixes_byte3 evex_prefixes)))

def evex_get_pp (evex_prefixes : (BitVec 32)) : (BitVec 2) :=
  (_get_evex_byte2_pp (Mk_evex_byte2 (_get_evex_prefixes_byte2 evex_prefixes)))

def evex_get_w (evex_prefixes : (BitVec 32)) : (BitVec 1) :=
  (_get_evex_byte2_w (Mk_evex_byte2 (_get_evex_prefixes_byte2 evex_prefixes)))

def undefined_modr_m (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_modr_m (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_modr_m_mod (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 7 6)

def _update_modr_m_mod (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 6 x)

def _set_modr_m_mod (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modr_m_mod r v)

def _get_modr_m_r_m (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_modr_m_r_m (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_modr_m_r_m (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modr_m_r_m r v)

def _get_modr_m_reg (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 5 3)

def _update_modr_m_reg (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 3 x)

def _set_modr_m_reg (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modr_m_reg r v)

def undefined_sib (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_sib (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_sib_base (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_sib_base (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_sib_base (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_sib_base r v)

def _get_sib_index (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 5 3)

def _update_sib_index (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 3 x)

def _update_segment_selectorbits_index (v : (BitVec 16)) (x : (BitVec 13)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 3 x)

def _set_sib_index (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_sib_index r v)

def _get_segment_selectorbits_index (v : (BitVec 16)) : (BitVec 13) :=
  (Sail.BitVec.extractLsb v 15 3)

def _set_segment_selectorbits_index (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 13)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_segment_selectorbits_index r v)

def _get_sib_scale (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 7 6)

def _update_sib_scale (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 6 x)

def _set_sib_scale (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_sib_scale r v)

def undefined_rflagsbits (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def Mk_rflagsbits (v : (BitVec 32)) : (BitVec 32) :=
  v

def _update_rflagsbits_ac (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_rflagsbits_ac (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_ac r v)

def _get_rflagsbits_af (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_rflagsbits_af (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_rflagsbits_af (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_af r v)

def _get_rflagsbits_cf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_rflagsbits_cf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_rflagsbits_cf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_cf r v)

def _get_rflagsbits_df (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _update_rflagsbits_df (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_rflagsbits_df (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_df r v)

def _get_rflagsbits_id (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 21 21)

def _update_rflagsbits_id (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _set_rflagsbits_id (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_id r v)

def _get_rflagsbits_intf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _update_rflagsbits_intf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_rflagsbits_intf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_intf r v)

def _get_rflagsbits_iopl (v : (BitVec 32)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 13 12)

def _update_rflagsbits_iopl (v : (BitVec 32)) (x : (BitVec 2)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 13 12 x)

def _set_rflagsbits_iopl (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_iopl r v)

def _get_rflagsbits_nt (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 14 14)

def _update_rflagsbits_nt (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 14 14 x)

def _set_rflagsbits_nt (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_nt r v)

def _get_rflagsbits_of (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _update_rflagsbits_of (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_rflagsbits_of (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_of r v)

def _get_rflagsbits_pf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_rflagsbits_pf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_rflagsbits_pf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_pf r v)

def _get_rflagsbits_res1 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_rflagsbits_res1 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_call_gate_descriptorbits_res1 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 39 32 x)

def _update_cr0bits_res1 (v : (BitVec 32)) (x : (BitVec 10)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 6 x)

def _update_cr3bits_res1 (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _update_cr4bits_res1 (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 15 15 x)

def _update_ia32_eferbits_res1 (v : (BitVec 12)) (x : (BitVec 7)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 7 1 x)

def _update_ia32e_page_tablesbits_res1 (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 8 x)

def _update_ia32e_pde_2mb_pagebits_res1 (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 9 x)

def _update_ia32e_pde_pg_tablebits_res1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ia32e_pdpte_1gb_pagebits_res1 (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 9 x)

def _update_ia32e_pdpte_pg_dirbits_res1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ia32e_pml4ebits_res1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ia32e_pte_4k_pagebits_res1 (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 9 x)

def _update_interrupt_trap_gate_descriptorbits_res1 (v : (BitVec 128)) (x : (BitVec 5)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 39 35 x)

def _update_system_segment_descriptorbits_res1 (v : (BitVec 128)) (x : (BitVec 2)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 54 53 x)

def _update_xcr0bits_res1 (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_rflagsbits_res1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_res1 r v)

def _get_call_gate_descriptorbits_res1 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_cr0bits_res1 (v : (BitVec 32)) : (BitVec 10) :=
  (Sail.BitVec.extractLsb v 15 6)

def _get_cr3bits_res1 (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _get_cr4bits_res1 (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)

def _get_ia32_eferbits_res1 (v : (BitVec 12)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 7 1)

def _get_ia32e_page_tablesbits_res1 (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 10 8)

def _get_ia32e_pde_2mb_pagebits_res1 (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 10 9)

def _get_ia32e_pde_pg_tablebits_res1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ia32e_pdpte_1gb_pagebits_res1 (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 10 9)

def _get_ia32e_pdpte_pg_dirbits_res1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ia32e_pml4ebits_res1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ia32e_pte_4k_pagebits_res1 (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 10 9)

def _get_interrupt_trap_gate_descriptorbits_res1 (v : (BitVec 128)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 39 35)

def _get_system_segment_descriptorbits_res1 (v : (BitVec 128)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 54 53)

def _get_xcr0bits_res1 (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _set_call_gate_descriptorbits_res1 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_res1 r v)

def _set_cr0bits_res1 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 10)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_res1 r v)

def _set_cr3bits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_res1 r v)

def _set_cr4bits_res1 (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_res1 r v)

def _set_ia32_eferbits_res1 (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_res1 r v)

def _set_ia32e_page_tablesbits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_res1 r v)

def _set_ia32e_pde_2mb_pagebits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_res1 r v)

def _set_ia32e_pde_pg_tablebits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_res1 r v)

def _set_ia32e_pdpte_1gb_pagebits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_res1 r v)

def _set_ia32e_pdpte_pg_dirbits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_res1 r v)

def _set_ia32e_pml4ebits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_res1 r v)

def _set_ia32e_pte_4k_pagebits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_res1 r v)

def _set_interrupt_trap_gate_descriptorbits_res1 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_res1 r v)

def _set_system_segment_descriptorbits_res1 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_res1 r v)

def _set_xcr0bits_res1 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_res1 r v)

def _get_rflagsbits_res2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_rflagsbits_res2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_call_gate_descriptorbits_res2 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 103 96 x)

def _update_cr0bits_res2 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _update_cr3bits_res2 (v : (BitVec 64)) (x : (BitVec 7)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 5 x)

def _update_cr4bits_res2 (v : (BitVec 33)) (x : (BitVec 2)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 27 26 x)

def _update_ia32_eferbits_res2 (v : (BitVec 12)) (x : (BitVec 1)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_ia32e_page_tablesbits_res2 (v : (BitVec 64)) (x : (BitVec 11)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 52 x)

def _update_ia32e_pde_2mb_pagebits_res2 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 20 13 x)

def _update_ia32e_pde_pg_tablebits_res2 (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 8 x)

def _update_ia32e_pdpte_1gb_pagebits_res2 (v : (BitVec 64)) (x : (BitVec 17)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 29 13 x)

def _update_ia32e_pdpte_pg_dirbits_res2 (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 8 x)

def _update_ia32e_pml4ebits_res2 (v : (BitVec 64)) (x : (BitVec 3)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 10 8 x)

def _update_interrupt_trap_gate_descriptorbits_res2 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 103 96 x)

def _update_system_segment_descriptorbits_res2 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 103 96 x)

def _update_xcr0bits_res2 (v : (BitVec 64)) (x : (BitVec 7)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 16 10 x)

def _set_rflagsbits_res2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_res2 r v)

def _get_call_gate_descriptorbits_res2 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 103 96)

def _get_cr0bits_res2 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _get_cr3bits_res2 (v : (BitVec 64)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 11 5)

def _get_cr4bits_res2 (v : (BitVec 33)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 27 26)

def _get_ia32_eferbits_res2 (v : (BitVec 12)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_ia32e_page_tablesbits_res2 (v : (BitVec 64)) : (BitVec 11) :=
  (Sail.BitVec.extractLsb v 62 52)

def _get_ia32e_pde_2mb_pagebits_res2 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 20 13)

def _get_ia32e_pde_pg_tablebits_res2 (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 10 8)

def _get_ia32e_pdpte_1gb_pagebits_res2 (v : (BitVec 64)) : (BitVec 17) :=
  (Sail.BitVec.extractLsb v 29 13)

def _get_ia32e_pdpte_pg_dirbits_res2 (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 10 8)

def _get_ia32e_pml4ebits_res2 (v : (BitVec 64)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 10 8)

def _get_interrupt_trap_gate_descriptorbits_res2 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 103 96)

def _get_system_segment_descriptorbits_res2 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 103 96)

def _get_xcr0bits_res2 (v : (BitVec 64)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 16 10)

def _set_call_gate_descriptorbits_res2 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_res2 r v)

def _set_cr0bits_res2 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_res2 r v)

def _set_cr3bits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_res2 r v)

def _set_cr4bits_res2 (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_res2 r v)

def _set_ia32_eferbits_res2 (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_res2 r v)

def _set_ia32e_page_tablesbits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 11)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_res2 r v)

def _set_ia32e_pde_2mb_pagebits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_res2 r v)

def _set_ia32e_pde_pg_tablebits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_res2 r v)

def _set_ia32e_pdpte_1gb_pagebits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 17)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_res2 r v)

def _set_ia32e_pdpte_pg_dirbits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_res2 r v)

def _set_ia32e_pml4ebits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_res2 r v)

def _set_interrupt_trap_gate_descriptorbits_res2 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_res2 r v)

def _set_system_segment_descriptorbits_res2 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_res2 r v)

def _set_xcr0bits_res2 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_res2 r v)

def _get_rflagsbits_res3 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_rflagsbits_res3 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_call_gate_descriptorbits_res3 (v : (BitVec 128)) (x : (BitVec 19)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 127 109 x)

def _update_cr0bits_res3 (v : (BitVec 32)) (x : (BitVec 10)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 28 19 x)

def _update_cr3bits_res3 (v : (BitVec 64)) (x : (BitVec 12)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 52 x)

def _update_cr4bits_res3 (v : (BitVec 33)) (x : (BitVec 3)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 31 29 x)

def _update_ia32e_pde_2mb_pagebits_res3 (v : (BitVec 64)) (x : (BitVec 7)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 52 x)

def _update_ia32e_pde_pg_tablebits_res3 (v : (BitVec 64)) (x : (BitVec 11)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 52 x)

def _update_ia32e_pdpte_1gb_pagebits_res3 (v : (BitVec 64)) (x : (BitVec 7)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 52 x)

def _update_ia32e_pdpte_pg_dirbits_res3 (v : (BitVec 64)) (x : (BitVec 11)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 52 x)

def _update_ia32e_pml4ebits_res3 (v : (BitVec 64)) (x : (BitVec 11)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 52 x)

def _update_ia32e_pte_4k_pagebits_res3 (v : (BitVec 64)) (x : (BitVec 7)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 58 52 x)

def _update_interrupt_trap_gate_descriptorbits_res3 (v : (BitVec 128)) (x : (BitVec 19)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 127 109 x)

def _update_system_segment_descriptorbits_res3 (v : (BitVec 128)) (x : (BitVec 19)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 127 109 x)

def _update_xcr0bits_res3 (v : (BitVec 64)) (x : (BitVec 45)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 19 x)

def _set_rflagsbits_res3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_res3 r v)

def _get_call_gate_descriptorbits_res3 (v : (BitVec 128)) : (BitVec 19) :=
  (Sail.BitVec.extractLsb v 127 109)

def _get_cr0bits_res3 (v : (BitVec 32)) : (BitVec 10) :=
  (Sail.BitVec.extractLsb v 28 19)

def _get_cr3bits_res3 (v : (BitVec 64)) : (BitVec 12) :=
  (Sail.BitVec.extractLsb v 63 52)

def _get_cr4bits_res3 (v : (BitVec 33)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 31 29)

def _get_ia32e_pde_2mb_pagebits_res3 (v : (BitVec 64)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 58 52)

def _get_ia32e_pde_pg_tablebits_res3 (v : (BitVec 64)) : (BitVec 11) :=
  (Sail.BitVec.extractLsb v 62 52)

def _get_ia32e_pdpte_1gb_pagebits_res3 (v : (BitVec 64)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 58 52)

def _get_ia32e_pdpte_pg_dirbits_res3 (v : (BitVec 64)) : (BitVec 11) :=
  (Sail.BitVec.extractLsb v 62 52)

def _get_ia32e_pml4ebits_res3 (v : (BitVec 64)) : (BitVec 11) :=
  (Sail.BitVec.extractLsb v 62 52)

def _get_ia32e_pte_4k_pagebits_res3 (v : (BitVec 64)) : (BitVec 7) :=
  (Sail.BitVec.extractLsb v 58 52)

def _get_interrupt_trap_gate_descriptorbits_res3 (v : (BitVec 128)) : (BitVec 19) :=
  (Sail.BitVec.extractLsb v 127 109)

def _get_system_segment_descriptorbits_res3 (v : (BitVec 128)) : (BitVec 19) :=
  (Sail.BitVec.extractLsb v 127 109)

def _get_xcr0bits_res3 (v : (BitVec 64)) : (BitVec 45) :=
  (Sail.BitVec.extractLsb v 63 19)

def _set_call_gate_descriptorbits_res3 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 19)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_res3 r v)

def _set_cr0bits_res3 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 10)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_res3 r v)

def _set_cr3bits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 12)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_res3 r v)

def _set_cr4bits_res3 (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_res3 r v)

def _set_ia32e_pde_2mb_pagebits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_res3 r v)

def _set_ia32e_pde_pg_tablebits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 11)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_res3 r v)

def _set_ia32e_pdpte_1gb_pagebits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_res3 r v)

def _set_ia32e_pdpte_pg_dirbits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 11)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_res3 r v)

def _set_ia32e_pml4ebits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 11)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_res3 r v)

def _set_ia32e_pte_4k_pagebits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 7)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_res3 r v)

def _set_interrupt_trap_gate_descriptorbits_res3 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 19)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_res3 r v)

def _set_system_segment_descriptorbits_res3 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 19)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_res3 r v)

def _set_xcr0bits_res3 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 45)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_res3 r v)

def _get_rflagsbits_res4 (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 15 15)

def _update_rflagsbits_res4 (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 15 15 x)

def _set_rflagsbits_res4 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_res4 r v)

def _get_rflagsbits_res5 (v : (BitVec 32)) : (BitVec 10) :=
  (Sail.BitVec.extractLsb v 31 22)

def _update_rflagsbits_res5 (v : (BitVec 32)) (x : (BitVec 10)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 22 x)

def _set_rflagsbits_res5 (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 10)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_res5 r v)

def _get_rflagsbits_rf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _update_rflagsbits_rf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _set_rflagsbits_rf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_rf r v)

def _get_rflagsbits_sf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_rflagsbits_sf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_rflagsbits_sf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_sf r v)

def _get_rflagsbits_tf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _update_rflagsbits_tf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_rflagsbits_tf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_tf r v)

def _get_rflagsbits_vif (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _update_rflagsbits_vif (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 19 19 x)

def _set_rflagsbits_vif (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_vif r v)

def _get_rflagsbits_vip (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 20 20)

def _update_rflagsbits_vip (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _set_rflagsbits_vip (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_vip r v)

def _get_rflagsbits_vm (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _update_rflagsbits_vm (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _set_rflagsbits_vm (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_vm r v)

def _get_rflagsbits_zf (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_rflagsbits_zf (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_rflagsbits_zf (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflagsbits_zf r v)

def undefined_cr0bits (_ : Unit) : SailM (BitVec 32) := do
  (undefined_bitvector 32)

def _get_cr0bits_am (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _update_cr0bits_am (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_cr0bits_am (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_am r v)

def _get_cr0bits_cd (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 30 30)

def _update_cr0bits_cd (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 30 30 x)

def _set_cr0bits_cd (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_cd r v)

def _get_cr0bits_em (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_cr0bits_em (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_cr0bits_em (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_em r v)

def _get_cr0bits_et (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_cr0bits_et (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_cr0bits_et (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_et r v)

def _get_cr0bits_mp (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_cr0bits_mp (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_cr0bits_mp (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_mp r v)

def _get_cr0bits_ne (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_cr0bits_ne (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_cr0bits_ne (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_ne r v)

def _get_cr0bits_nw (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 29 29)

def _update_cr0bits_nw (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 29 29 x)

def _set_cr0bits_nw (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_nw r v)

def _get_cr0bits_pe (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_cr0bits_pe (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_cr0bits_pe (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_pe r v)

def _get_cr0bits_pg (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 31 31)

def _update_cr0bits_pg (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 31 31 x)

def _set_cr0bits_pg (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_pg r v)

def _get_cr0bits_ts (v : (BitVec 32)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_cr0bits_ts (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_cr0bits_ts (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_ts r v)

def _update_cr0bits_wp (v : (BitVec 32)) (x : (BitVec 1)) : (BitVec 32) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _set_cr0bits_wp (r_ref : (RegisterRef (BitVec 32))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr0bits_wp r v)

def undefined_cr3bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _get_cr3bits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_cr3bits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_page_tablesbits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pde_2mb_pagebits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pde_pg_tablebits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pdpte_1gb_pagebits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pdpte_pg_dirbits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pml4ebits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_ia32e_pte_4k_pagebits_pcd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_cr3bits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_pcd r v)

def _get_ia32e_page_tablesbits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pde_2mb_pagebits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pde_pg_tablebits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pdpte_1gb_pagebits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pdpte_pg_dirbits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pml4ebits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_ia32e_pte_4k_pagebits_pcd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _set_ia32e_page_tablesbits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_pcd r v)

def _set_ia32e_pde_2mb_pagebits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_pcd r v)

def _set_ia32e_pde_pg_tablebits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_pcd r v)

def _set_ia32e_pdpte_1gb_pagebits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_pcd r v)

def _set_ia32e_pdpte_pg_dirbits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_pcd r v)

def _set_ia32e_pml4ebits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_pcd r v)

def _set_ia32e_pte_4k_pagebits_pcd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_pcd r v)

def _update_cr3bits_pdb (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_cr3bits_pdb (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_pdb r v)

def _get_cr3bits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_cr3bits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_page_tablesbits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pde_2mb_pagebits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pde_pg_tablebits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pdpte_1gb_pagebits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pdpte_pg_dirbits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pml4ebits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_ia32e_pte_4k_pagebits_pwt (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_cr3bits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr3bits_pwt r v)

def _get_ia32e_page_tablesbits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pde_2mb_pagebits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pde_pg_tablebits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pdpte_1gb_pagebits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pdpte_pg_dirbits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pml4ebits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_ia32e_pte_4k_pagebits_pwt (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _set_ia32e_page_tablesbits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_pwt r v)

def _set_ia32e_pde_2mb_pagebits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_pwt r v)

def _set_ia32e_pde_pg_tablebits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_pwt r v)

def _set_ia32e_pdpte_1gb_pagebits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_pwt r v)

def _set_ia32e_pdpte_pg_dirbits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_pwt r v)

def _set_ia32e_pml4ebits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_pwt r v)

def _set_ia32e_pte_4k_pagebits_pwt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_pwt r v)

def undefined_cr4bits (_ : Unit) : SailM (BitVec 33) := do
  (undefined_bitvector 33)

def _get_cr4bits_cet (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 23 23)

def _update_cr4bits_cet (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 23 23 x)

def _set_cr4bits_cet (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_cet r v)

def _get_cr4bits_de (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_cr4bits_de (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_cr4bits_de (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_de r v)

def _get_cr4bits_fred (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 32 32)

def _update_cr4bits_fred (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 32 32 x)

def _set_cr4bits_fred (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_fred r v)

def _get_cr4bits_fsgsbase (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 16 16)

def _update_cr4bits_fsgsbase (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 16 16 x)

def _set_cr4bits_fsgsbase (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_fsgsbase r v)

def _get_cr4bits_kl (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 19 19)

def _update_cr4bits_kl (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 19 19 x)

def _set_cr4bits_kl (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_kl r v)

def _get_cr4bits_la57 (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _update_cr4bits_la57 (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _set_cr4bits_la57 (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_la57 r v)

def _get_cr4bits_lam_sup (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 28 28)

def _update_cr4bits_lam_sup (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 28 28 x)

def _set_cr4bits_lam_sup (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_lam_sup r v)

def _get_cr4bits_mce (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_cr4bits_mce (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_cr4bits_mce (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_mce r v)

def _get_cr4bits_osfxsr (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _update_cr4bits_osfxsr (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_cr4bits_osfxsr (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_osfxsr r v)

def _get_cr4bits_osxmmexcpt (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _update_cr4bits_osxmmexcpt (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_cr4bits_osxmmexcpt (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_osxmmexcpt r v)

def _get_cr4bits_osxsave (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _update_cr4bits_osxsave (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_cr4bits_osxsave (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_osxsave r v)

def _get_cr4bits_pae (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_cr4bits_pae (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_cr4bits_pae (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pae r v)

def _get_cr4bits_pce (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _update_cr4bits_pce (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_cr4bits_pce (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pce r v)

def _get_cr4bits_pcide (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _update_cr4bits_pcide (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _set_cr4bits_pcide (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pcide r v)

def _get_cr4bits_pge (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_cr4bits_pge (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_cr4bits_pge (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pge r v)

def _get_cr4bits_pke (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 22 22)

def _update_cr4bits_pke (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 22 22 x)

def _set_cr4bits_pke (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pke r v)

def _get_cr4bits_pks (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 24 24)

def _update_cr4bits_pks (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 24 24 x)

def _set_cr4bits_pks (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pks r v)

def _get_cr4bits_pse (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_cr4bits_pse (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_cr4bits_pse (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pse r v)

def _get_cr4bits_pvi (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_cr4bits_pvi (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_cr4bits_pvi (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_pvi r v)

def _update_cr4bits_smap (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 21 21 x)

def _set_cr4bits_smap (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_smap r v)

def _update_cr4bits_smep (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 20 20 x)

def _set_cr4bits_smep (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_smep r v)

def _get_cr4bits_smxe (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 14 14)

def _update_cr4bits_smxe (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 14 14 x)

def _set_cr4bits_smxe (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_smxe r v)

def _get_cr4bits_tsd (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_cr4bits_tsd (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_cr4bits_tsd (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_tsd r v)

def _get_cr4bits_uintr (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 25 25)

def _update_cr4bits_uintr (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 25 25 x)

def _set_cr4bits_uintr (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_uintr r v)

def _get_cr4bits_umip (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _update_cr4bits_umip (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_cr4bits_umip (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_umip r v)

def _get_cr4bits_vme (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_cr4bits_vme (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_cr4bits_vme (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_vme r v)

def _get_cr4bits_vmxe (v : (BitVec 33)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 13 13)

def _update_cr4bits_vmxe (v : (BitVec 33)) (x : (BitVec 1)) : (BitVec 33) :=
  (Sail.BitVec.updateSubrange v 13 13 x)

def _set_cr4bits_vmxe (r_ref : (RegisterRef (BitVec 33))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr4bits_vmxe r v)

def undefined_cr8bits (_ : Unit) : SailM (BitVec 4) := do
  (undefined_bitvector 4)

def Mk_cr8bits (v : (BitVec 4)) : (BitVec 4) :=
  v

def _get_cr8bits_cr8_trpl (v : (BitVec 4)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _update_cr8bits_cr8_trpl (v : (BitVec 4)) (x : (BitVec 4)) : (BitVec 4) :=
  (Sail.BitVec.updateSubrange v 3 0 x)

def _set_cr8bits_cr8_trpl (r_ref : (RegisterRef (BitVec 4))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_cr8bits_cr8_trpl r v)

def undefined_xcr0bits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_xcr0bits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_xcr0bits_avx_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_xcr0bits_avx_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_xcr0bits_avx_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_avx_state r v)

def _get_xcr0bits_bndcsr_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_xcr0bits_bndcsr_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_xcr0bits_bndcsr_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_bndcsr_state r v)

def _get_xcr0bits_bndreg_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_xcr0bits_bndreg_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_xcr0bits_bndreg_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_bndreg_state r v)

def _get_xcr0bits_fpu_mmx_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_xcr0bits_fpu_mmx_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_xcr0bits_fpu_mmx_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_fpu_mmx_state r v)

def _get_xcr0bits_hi16_zmm_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_xcr0bits_hi16_zmm_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_xcr0bits_hi16_zmm_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_hi16_zmm_state r v)

def _get_xcr0bits_opmask_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _update_xcr0bits_opmask_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_xcr0bits_opmask_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_opmask_state r v)

def _get_xcr0bits_pkru_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _update_xcr0bits_pkru_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _set_xcr0bits_pkru_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_pkru_state r v)

def _get_xcr0bits_sse_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_xcr0bits_sse_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_xcr0bits_sse_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_sse_state r v)

def _get_xcr0bits_tileconfig_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 17 17)

def _update_xcr0bits_tileconfig_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 17 17 x)

def _set_xcr0bits_tileconfig_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_tileconfig_state r v)

def _get_xcr0bits_tiledata_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 18 18)

def _update_xcr0bits_tiledata_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 18 18 x)

def _set_xcr0bits_tiledata_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_tiledata_state r v)

def _get_xcr0bits_zmm_hi256_state (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_xcr0bits_zmm_hi256_state (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_xcr0bits_zmm_hi256_state (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_xcr0bits_zmm_hi256_state r v)

def undefined_ia32_eferbits (_ : Unit) : SailM (BitVec 12) := do
  (undefined_bitvector 12)

def _get_ia32_eferbits_lma (v : (BitVec 12)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _update_ia32_eferbits_lma (v : (BitVec 12)) (x : (BitVec 1)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_ia32_eferbits_lma (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_lma r v)

def _get_ia32_eferbits_lme (v : (BitVec 12)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _update_ia32_eferbits_lme (v : (BitVec 12)) (x : (BitVec 1)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _set_ia32_eferbits_lme (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_lme r v)

def _update_ia32_eferbits_nxe (v : (BitVec 12)) (x : (BitVec 1)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_ia32_eferbits_nxe (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_nxe r v)

def _get_ia32_eferbits_sce (v : (BitVec 12)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_ia32_eferbits_sce (v : (BitVec 12)) (x : (BitVec 1)) : (BitVec 12) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_ia32_eferbits_sce (r_ref : (RegisterRef (BitVec 12))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32_eferbits_sce r v)

