import Out.Prelude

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

def undefined_hidden_segment_registerbits (_ : Unit) : SailM (BitVec 112) := do
  (undefined_bitvector 112)

def Mk_hidden_segment_registerbits (v : (BitVec 112)) : (BitVec 112) :=
  v

def _get_hidden_segment_registerbits_attr (v : (BitVec 112)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 111 96)

def _update_hidden_segment_registerbits_attr (v : (BitVec 112)) (x : (BitVec 16)) : (BitVec 112) :=
  (Sail.BitVec.updateSubrange v 111 96 x)

def _set_hidden_segment_registerbits_attr (r_ref : (RegisterRef (BitVec 112))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_hidden_segment_registerbits_attr r v)

def _get_hidden_segment_registerbits_base_addr (v : (BitVec 112)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)

def _update_hidden_segment_registerbits_base_addr (v : (BitVec 112)) (x : (BitVec 64)) : (BitVec 112) :=
  (Sail.BitVec.updateSubrange v 63 0 x)

def _update_gdtr_idtrbits_base_addr (v : (BitVec 80)) (x : (BitVec 64)) : (BitVec 80) :=
  (Sail.BitVec.updateSubrange v 63 0 x)

def _set_hidden_segment_registerbits_base_addr (r_ref : (RegisterRef (BitVec 112))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_hidden_segment_registerbits_base_addr r v)

def _get_gdtr_idtrbits_base_addr (v : (BitVec 80)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v 63 0)

def _set_gdtr_idtrbits_base_addr (r_ref : (RegisterRef (BitVec 80))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_gdtr_idtrbits_base_addr r v)

def _get_hidden_segment_registerbits_limit (v : (BitVec 112)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 95 64)

def _update_hidden_segment_registerbits_limit (v : (BitVec 112)) (x : (BitVec 32)) : (BitVec 112) :=
  (Sail.BitVec.updateSubrange v 95 64 x)

def _update_gdtr_idtrbits_limit (v : (BitVec 80)) (x : (BitVec 16)) : (BitVec 80) :=
  (Sail.BitVec.updateSubrange v 79 64 x)

def _set_hidden_segment_registerbits_limit (r_ref : (RegisterRef (BitVec 112))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_hidden_segment_registerbits_limit r v)

def _get_gdtr_idtrbits_limit (v : (BitVec 80)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 79 64)

def _set_gdtr_idtrbits_limit (r_ref : (RegisterRef (BitVec 80))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_gdtr_idtrbits_limit r v)

def undefined_segment_selectorbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def _update_segment_selectorbits_rpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 1 0 x)

def _set_segment_selectorbits_rpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_segment_selectorbits_rpl r v)

def _get_segment_selectorbits_ti (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_segment_selectorbits_ti (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_segment_selectorbits_ti (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_segment_selectorbits_ti r v)

def undefined_gdtr_idtrbits (_ : Unit) : SailM (BitVec 80) := do
  (undefined_bitvector 80)

def Mk_gdtr_idtrbits (v : (BitVec 80)) : (BitVec 80) :=
  v

def undefined_code_segment_descriptorbits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_code_segment_descriptorbits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_code_segment_descriptorbits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)

def _update_code_segment_descriptorbits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)

def _update_code_segment_descriptor_attributesbits_a (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_data_segment_descriptor_attributesbits_a (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_data_segment_descriptorbits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 40 40 x)

def _update_ia32e_pde_2mb_pagebits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_ia32e_pde_pg_tablebits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_ia32e_pdpte_1gb_pagebits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_ia32e_pdpte_pg_dirbits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_ia32e_pml4ebits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _update_ia32e_pte_4k_pagebits_a (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 5 5 x)

def _set_code_segment_descriptorbits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_a r v)

def _get_code_segment_descriptor_attributesbits_a (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_data_segment_descriptor_attributesbits_a (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_data_segment_descriptorbits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 40 40)

def _get_ia32e_pde_2mb_pagebits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_ia32e_pde_pg_tablebits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_ia32e_pdpte_1gb_pagebits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_ia32e_pdpte_pg_dirbits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_ia32e_pml4ebits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _get_ia32e_pte_4k_pagebits_a (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 5 5)

def _set_code_segment_descriptor_attributesbits_a (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_a r v)

def _set_data_segment_descriptor_attributesbits_a (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_a r v)

def _set_data_segment_descriptorbits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_a r v)

def _set_ia32e_page_tablesbits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_a r v)

def _set_ia32e_pde_2mb_pagebits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_a r v)

def _set_ia32e_pde_pg_tablebits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_a r v)

def _set_ia32e_pdpte_1gb_pagebits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_a r v)

def _set_ia32e_pdpte_pg_dirbits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_a r v)

def _set_ia32e_pml4ebits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_a r v)

def _set_ia32e_pte_4k_pagebits_a (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_a r v)

def _get_code_segment_descriptorbits_avl (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _update_code_segment_descriptorbits_avl (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)

def _update_code_segment_descriptor_attributesbits_avl (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_data_segment_descriptor_attributesbits_avl (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_data_segment_descriptorbits_avl (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 52 52 x)

def _update_system_segment_descriptor_attributesbits_avl (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_system_segment_descriptorbits_avl (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 52 52 x)

def _set_code_segment_descriptorbits_avl (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_avl r v)

def _get_code_segment_descriptor_attributesbits_avl (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_data_segment_descriptor_attributesbits_avl (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_data_segment_descriptorbits_avl (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _get_system_segment_descriptor_attributesbits_avl (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_system_segment_descriptorbits_avl (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 52 52)

def _set_code_segment_descriptor_attributesbits_avl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_avl r v)

def _set_data_segment_descriptor_attributesbits_avl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_avl r v)

def _set_data_segment_descriptorbits_avl (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_avl r v)

def _set_system_segment_descriptor_attributesbits_avl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_avl r v)

def _set_system_segment_descriptorbits_avl (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_avl r v)

def _get_code_segment_descriptorbits_base15_0 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _update_code_segment_descriptorbits_base15_0 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)

def _update_data_segment_descriptorbits_base15_0 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 31 16 x)

def _update_system_segment_descriptorbits_base15_0 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 31 16 x)

def _set_code_segment_descriptorbits_base15_0 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_base15_0 r v)

def _get_data_segment_descriptorbits_base15_0 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _get_system_segment_descriptorbits_base15_0 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _set_data_segment_descriptorbits_base15_0 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_base15_0 r v)

def _set_system_segment_descriptorbits_base15_0 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_base15_0 r v)

def _get_code_segment_descriptorbits_base23_16 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _update_code_segment_descriptorbits_base23_16 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)

def _update_data_segment_descriptorbits_base23_16 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 39 32 x)

def _update_system_segment_descriptorbits_base23_16 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 39 32 x)

def _set_code_segment_descriptorbits_base23_16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_base23_16 r v)

def _get_data_segment_descriptorbits_base23_16 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _get_system_segment_descriptorbits_base23_16 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 39 32)

def _set_data_segment_descriptorbits_base23_16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_base23_16 r v)

def _set_system_segment_descriptorbits_base23_16 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_base23_16 r v)

def _get_code_segment_descriptorbits_base31_24 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 63 56)

def _update_code_segment_descriptorbits_base31_24 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 56 x)

def _update_data_segment_descriptorbits_base31_24 (v : (BitVec 64)) (x : (BitVec 8)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 56 x)

def _update_system_segment_descriptorbits_base31_24 (v : (BitVec 128)) (x : (BitVec 8)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 63 56 x)

def _set_code_segment_descriptorbits_base31_24 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_base31_24 r v)

def _get_data_segment_descriptorbits_base31_24 (v : (BitVec 64)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 63 56)

def _get_system_segment_descriptorbits_base31_24 (v : (BitVec 128)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 63 56)

def _set_data_segment_descriptorbits_base31_24 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_base31_24 r v)

def _set_system_segment_descriptorbits_base31_24 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_base31_24 r v)

def _get_code_segment_descriptorbits_c (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)

def _update_code_segment_descriptorbits_c (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)

def _update_code_segment_descriptor_attributesbits_c (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_code_segment_descriptorbits_c (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_c r v)

def _get_code_segment_descriptor_attributesbits_c (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_code_segment_descriptor_attributesbits_c (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_c r v)

def _get_code_segment_descriptorbits_d (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)

def _update_code_segment_descriptorbits_d (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)

def _update_code_segment_descriptor_attributesbits_d (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _update_ia32e_pde_2mb_pagebits_d (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ia32e_pdpte_1gb_pagebits_d (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _update_ia32e_pte_4k_pagebits_d (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_code_segment_descriptorbits_d (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_d r v)

def _get_code_segment_descriptor_attributesbits_d (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_ia32e_pde_2mb_pagebits_d (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ia32e_pdpte_1gb_pagebits_d (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _get_ia32e_pte_4k_pagebits_d (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _set_code_segment_descriptor_attributesbits_d (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_d r v)

def _set_ia32e_page_tablesbits_d (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_d r v)

def _set_ia32e_pde_2mb_pagebits_d (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_d r v)

def _set_ia32e_pdpte_1gb_pagebits_d (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_d r v)

def _set_ia32e_pte_4k_pagebits_d (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_d r v)

def _get_code_segment_descriptorbits_dpl (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 46 45)

def _update_code_segment_descriptorbits_dpl (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 46 45 x)

def _update_call_gate_descriptor_attributesbits_dpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 6 5 x)

def _update_call_gate_descriptorbits_dpl (v : (BitVec 128)) (x : (BitVec 2)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 46 45 x)

def _update_code_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 6 5 x)

def _update_data_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 6 5 x)

def _update_data_segment_descriptorbits_dpl (v : (BitVec 64)) (x : (BitVec 2)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 46 45 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_dpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 9 8 x)

def _update_interrupt_trap_gate_descriptorbits_dpl (v : (BitVec 128)) (x : (BitVec 2)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 46 45 x)

def _update_system_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) (x : (BitVec 2)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 6 5 x)

def _update_system_segment_descriptorbits_dpl (v : (BitVec 128)) (x : (BitVec 2)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 46 45 x)

def _set_code_segment_descriptorbits_dpl (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_dpl r v)

def _get_call_gate_descriptor_attributesbits_dpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 6 5)

def _get_call_gate_descriptorbits_dpl (v : (BitVec 128)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 46 45)

def _get_code_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 6 5)

def _get_data_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 6 5)

def _get_data_segment_descriptorbits_dpl (v : (BitVec 64)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 46 45)

def _get_interrupt_trap_gate_descriptor_attributesbits_dpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 9 8)

def _get_interrupt_trap_gate_descriptorbits_dpl (v : (BitVec 128)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 46 45)

def _get_system_segment_descriptor_attributesbits_dpl (v : (BitVec 16)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 6 5)

def _get_system_segment_descriptorbits_dpl (v : (BitVec 128)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 46 45)

def _set_call_gate_descriptor_attributesbits_dpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_dpl r v)

def _set_call_gate_descriptorbits_dpl (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_dpl r v)

def _set_code_segment_descriptor_attributesbits_dpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_dpl r v)

def _set_data_segment_descriptor_attributesbits_dpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_dpl r v)

def _set_data_segment_descriptorbits_dpl (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_dpl r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_dpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_dpl r v)

def _set_interrupt_trap_gate_descriptorbits_dpl (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_dpl r v)

def _set_system_segment_descriptor_attributesbits_dpl (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_dpl r v)

def _set_system_segment_descriptorbits_dpl (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_dpl r v)

def _get_code_segment_descriptorbits_g (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)

def _update_code_segment_descriptorbits_g (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)

def _update_code_segment_descriptor_attributesbits_g (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_data_segment_descriptor_attributesbits_g (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _update_data_segment_descriptorbits_g (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 55 55 x)

def _update_ia32e_pde_2mb_pagebits_g (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_ia32e_pdpte_1gb_pagebits_g (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_ia32e_pte_4k_pagebits_g (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 8 8 x)

def _update_system_segment_descriptor_attributesbits_g (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 9 9 x)

def _update_system_segment_descriptorbits_g (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 55 55 x)

def _set_code_segment_descriptorbits_g (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_g r v)

def _get_code_segment_descriptor_attributesbits_g (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_data_segment_descriptor_attributesbits_g (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _get_data_segment_descriptorbits_g (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)

def _get_ia32e_pde_2mb_pagebits_g (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_ia32e_pdpte_1gb_pagebits_g (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_ia32e_pte_4k_pagebits_g (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 8 8)

def _get_system_segment_descriptor_attributesbits_g (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 9 9)

def _get_system_segment_descriptorbits_g (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 55 55)

def _set_code_segment_descriptor_attributesbits_g (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_g r v)

def _set_data_segment_descriptor_attributesbits_g (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_g r v)

def _set_data_segment_descriptorbits_g (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_g r v)

def _set_ia32e_pde_2mb_pagebits_g (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_g r v)

def _set_ia32e_pdpte_1gb_pagebits_g (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_g r v)

def _set_ia32e_pte_4k_pagebits_g (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_g r v)

def _set_system_segment_descriptor_attributesbits_g (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_g r v)

def _set_system_segment_descriptorbits_g (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_g r v)

def _get_code_segment_descriptorbits_limit15_0 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _update_code_segment_descriptorbits_limit15_0 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _update_data_segment_descriptorbits_limit15_0 (v : (BitVec 64)) (x : (BitVec 16)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _update_system_segment_descriptorbits_limit15_0 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _set_code_segment_descriptorbits_limit15_0 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_limit15_0 r v)

def _get_data_segment_descriptorbits_limit15_0 (v : (BitVec 64)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _get_system_segment_descriptorbits_limit15_0 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _set_data_segment_descriptorbits_limit15_0 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_limit15_0 r v)

def _set_system_segment_descriptorbits_limit15_0 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_limit15_0 r v)

def _get_code_segment_descriptorbits_limit19_16 (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 51 48)

def _update_code_segment_descriptorbits_limit19_16 (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 48 x)

def _update_data_segment_descriptorbits_limit19_16 (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 48 x)

def _update_system_segment_descriptorbits_limit19_16 (v : (BitVec 128)) (x : (BitVec 4)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 51 48 x)

def _set_code_segment_descriptorbits_limit19_16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_limit19_16 r v)

def _get_data_segment_descriptorbits_limit19_16 (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 51 48)

def _get_system_segment_descriptorbits_limit19_16 (v : (BitVec 128)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 51 48)

def _set_data_segment_descriptorbits_limit19_16 (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_limit19_16 r v)

def _set_system_segment_descriptorbits_limit19_16 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_limit19_16 r v)

def _get_code_segment_descriptorbits_msb_of_type (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 43 43)

def _update_code_segment_descriptorbits_msb_of_type (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 43 x)

def _update_code_segment_descriptor_attributesbits_msb_of_type (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_data_segment_descriptor_attributesbits_msb_of_type (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _update_data_segment_descriptorbits_msb_of_type (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 43 43 x)

def _set_code_segment_descriptorbits_msb_of_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_msb_of_type r v)

def _get_code_segment_descriptor_attributesbits_msb_of_type (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_data_segment_descriptor_attributesbits_msb_of_type (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _get_data_segment_descriptorbits_msb_of_type (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 43 43)

def _set_code_segment_descriptor_attributesbits_msb_of_type (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_msb_of_type r v)

def _set_data_segment_descriptor_attributesbits_msb_of_type (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_msb_of_type r v)

def _set_data_segment_descriptorbits_msb_of_type (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_msb_of_type r v)

def _get_code_segment_descriptorbits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 47 47)

def _update_code_segment_descriptorbits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 47 x)

def _update_call_gate_descriptor_attributesbits_p (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_call_gate_descriptorbits_p (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 47 47 x)

def _update_code_segment_descriptor_attributesbits_p (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_data_segment_descriptor_attributesbits_p (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_data_segment_descriptorbits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 47 47 x)

def _update_ia32e_page_tablesbits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pde_2mb_pagebits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pde_pg_tablebits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pdpte_1gb_pagebits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pdpte_pg_dirbits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pml4ebits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_ia32e_pte_4k_pagebits_p (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_p (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _update_interrupt_trap_gate_descriptorbits_p (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 47 47 x)

def _update_system_segment_descriptor_attributesbits_p (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_system_segment_descriptorbits_p (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 47 47 x)

def _set_code_segment_descriptorbits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_p r v)

def _get_call_gate_descriptor_attributesbits_p (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_call_gate_descriptorbits_p (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 47 47)

def _get_code_segment_descriptor_attributesbits_p (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_data_segment_descriptor_attributesbits_p (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_data_segment_descriptorbits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 47 47)

def _get_ia32e_pde_2mb_pagebits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_ia32e_pde_pg_tablebits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_ia32e_pdpte_1gb_pagebits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_ia32e_pdpte_pg_dirbits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_ia32e_pml4ebits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_ia32e_pte_4k_pagebits_p (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _get_interrupt_trap_gate_descriptor_attributesbits_p (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _get_interrupt_trap_gate_descriptorbits_p (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 47 47)

def _get_system_segment_descriptor_attributesbits_p (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_system_segment_descriptorbits_p (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 47 47)

def _set_call_gate_descriptor_attributesbits_p (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_p r v)

def _set_call_gate_descriptorbits_p (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_p r v)

def _set_code_segment_descriptor_attributesbits_p (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_p r v)

def _set_data_segment_descriptor_attributesbits_p (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_p r v)

def _set_data_segment_descriptorbits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_p r v)

def _set_ia32e_page_tablesbits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_p r v)

def _set_ia32e_pde_2mb_pagebits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_p r v)

def _set_ia32e_pde_pg_tablebits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_p r v)

def _set_ia32e_pdpte_1gb_pagebits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_p r v)

def _set_ia32e_pdpte_pg_dirbits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_p r v)

def _set_ia32e_pml4ebits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_p r v)

def _set_ia32e_pte_4k_pagebits_p (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_p r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_p (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_p r v)

def _set_interrupt_trap_gate_descriptorbits_p (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_p r v)

def _set_system_segment_descriptor_attributesbits_p (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_p r v)

def _set_system_segment_descriptorbits_p (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_p r v)

def _get_code_segment_descriptorbits_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _update_code_segment_descriptorbits_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 44 44 x)

def _update_call_gate_descriptor_attributesbits_s (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_call_gate_descriptorbits_s (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 44 44 x)

def _update_code_segment_descriptor_attributesbits_s (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_data_segment_descriptor_attributesbits_s (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_data_segment_descriptorbits_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 44 44 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_s (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_interrupt_trap_gate_descriptorbits_s (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 44 44 x)

def _update_system_segment_descriptor_attributesbits_s (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _update_system_segment_descriptorbits_s (v : (BitVec 128)) (x : (BitVec 1)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 44 44 x)

def _set_code_segment_descriptorbits_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptorbits_s r v)

def _get_call_gate_descriptor_attributesbits_s (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_call_gate_descriptorbits_s (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _get_code_segment_descriptor_attributesbits_s (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_data_segment_descriptor_attributesbits_s (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_data_segment_descriptorbits_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _get_interrupt_trap_gate_descriptor_attributesbits_s (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_interrupt_trap_gate_descriptorbits_s (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _get_system_segment_descriptor_attributesbits_s (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _get_system_segment_descriptorbits_s (v : (BitVec 128)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 44 44)

def _set_call_gate_descriptor_attributesbits_s (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_s r v)

def _set_call_gate_descriptorbits_s (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_s r v)

def _set_code_segment_descriptor_attributesbits_s (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_s r v)

def _set_data_segment_descriptor_attributesbits_s (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_s r v)

def _set_data_segment_descriptorbits_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_s r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_s (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_s r v)

def _set_interrupt_trap_gate_descriptorbits_s (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_s r v)

def _set_system_segment_descriptor_attributesbits_s (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_s r v)

def _set_system_segment_descriptorbits_s (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_s r v)

def undefined_code_segment_descriptor_attributesbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def _get_code_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)

def _update_code_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) (x : (BitVec 4)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 12 x)

def _update_call_gate_descriptor_attributesbits_unknownbits (v : (BitVec 16)) (x : (BitVec 8)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 8 x)

def _update_data_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) (x : (BitVec 4)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 12 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_unknownbits (v : (BitVec 16)) (x : (BitVec 5)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 11 x)

def _update_system_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) (x : (BitVec 6)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 15 10 x)

def _set_code_segment_descriptor_attributesbits_unknownbits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_code_segment_descriptor_attributesbits_unknownbits r v)

def _get_call_gate_descriptor_attributesbits_unknownbits (v : (BitVec 16)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v 15 8)

def _get_data_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 15 12)

def _get_interrupt_trap_gate_descriptor_attributesbits_unknownbits (v : (BitVec 16)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 15 11)

def _get_system_segment_descriptor_attributesbits_unknownbits (v : (BitVec 16)) : (BitVec 6) :=
  (Sail.BitVec.extractLsb v 15 10)

def _set_call_gate_descriptor_attributesbits_unknownbits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_unknownbits r v)

def _set_data_segment_descriptor_attributesbits_unknownbits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_unknownbits r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_unknownbits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_unknownbits r v)

def _set_system_segment_descriptor_attributesbits_unknownbits (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 6)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_unknownbits r v)

def undefined_data_segment_descriptorbits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_data_segment_descriptorbits (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_data_segment_descriptorbits_d_b (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 54 54)

def _update_data_segment_descriptorbits_d_b (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 54 54 x)

def _update_data_segment_descriptor_attributesbits_d_b (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 10 10 x)

def _set_data_segment_descriptorbits_d_b (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_d_b r v)

def _get_data_segment_descriptor_attributesbits_d_b (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 10 10)

def _set_data_segment_descriptor_attributesbits_d_b (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_d_b r v)

def _get_data_segment_descriptorbits_e (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 42 42)

def _update_data_segment_descriptorbits_e (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 42 42 x)

def _update_data_segment_descriptor_attributesbits_e (v : (BitVec 16)) (x : (BitVec 1)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_data_segment_descriptorbits_e (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptorbits_e r v)

def _get_data_segment_descriptor_attributesbits_e (v : (BitVec 16)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_data_segment_descriptor_attributesbits_e (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_data_segment_descriptor_attributesbits_e r v)

def undefined_data_segment_descriptor_attributesbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def Mk_data_segment_descriptor_attributesbits (v : (BitVec 16)) : (BitVec 16) :=
  v

def undefined_system_segment_descriptorbits (_ : Unit) : SailM (BitVec 128) := do
  (undefined_bitvector 128)

def Mk_system_segment_descriptorbits (v : (BitVec 128)) : (BitVec 128) :=
  v

def _get_system_segment_descriptorbits_all_zeroes? (v : (BitVec 128)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 108 104)

def _update_system_segment_descriptorbits_all_zeroes? (v : (BitVec 128)) (x : (BitVec 5)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 108 104 x)

def _update_call_gate_descriptorbits_all_zeroes? (v : (BitVec 128)) (x : (BitVec 5)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 108 104 x)

def _update_interrupt_trap_gate_descriptorbits_all_zeroes? (v : (BitVec 128)) (x : (BitVec 5)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 108 104 x)

def _set_system_segment_descriptorbits_all_zeroes? (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_all_zeroes? r v)

def _get_call_gate_descriptorbits_all_zeroes? (v : (BitVec 128)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 108 104)

def _get_interrupt_trap_gate_descriptorbits_all_zeroes? (v : (BitVec 128)) : (BitVec 5) :=
  (Sail.BitVec.extractLsb v 108 104)

def _set_call_gate_descriptorbits_all_zeroes? (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_all_zeroes? r v)

def _set_interrupt_trap_gate_descriptorbits_all_zeroes? (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 5)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_all_zeroes? r v)

def _get_system_segment_descriptorbits_base63_32 (v : (BitVec 128)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 95 64)

def _update_system_segment_descriptorbits_base63_32 (v : (BitVec 128)) (x : (BitVec 32)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 95 64 x)

def _set_system_segment_descriptorbits_base63_32 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_base63_32 r v)

def _get_system_segment_descriptorbits_sailtype (v : (BitVec 128)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 43 40)

def _update_system_segment_descriptorbits_sailtype (v : (BitVec 128)) (x : (BitVec 4)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 43 40 x)

def _update_call_gate_descriptor_attributesbits_sailtype (v : (BitVec 16)) (x : (BitVec 4)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 3 0 x)

def _update_call_gate_descriptorbits_sailtype (v : (BitVec 128)) (x : (BitVec 4)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 43 40 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_sailtype (v : (BitVec 16)) (x : (BitVec 4)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 6 3 x)

def _update_interrupt_trap_gate_descriptorbits_sailtype (v : (BitVec 128)) (x : (BitVec 4)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 43 40 x)

def _update_system_segment_descriptor_attributesbits_sailtype (v : (BitVec 16)) (x : (BitVec 4)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 3 0 x)

def _set_system_segment_descriptorbits_sailtype (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptorbits_sailtype r v)

def _get_call_gate_descriptor_attributesbits_sailtype (v : (BitVec 16)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _get_call_gate_descriptorbits_sailtype (v : (BitVec 128)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 43 40)

def _get_interrupt_trap_gate_descriptor_attributesbits_sailtype (v : (BitVec 16)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 6 3)

def _get_interrupt_trap_gate_descriptorbits_sailtype (v : (BitVec 128)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 43 40)

def _get_system_segment_descriptor_attributesbits_sailtype (v : (BitVec 16)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 3 0)

def _set_call_gate_descriptor_attributesbits_sailtype (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptor_attributesbits_sailtype r v)

def _set_call_gate_descriptorbits_sailtype (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_sailtype r v)

def _set_interrupt_trap_gate_descriptor_attributesbits_sailtype (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_sailtype r v)

def _set_interrupt_trap_gate_descriptorbits_sailtype (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_sailtype r v)

def _set_system_segment_descriptor_attributesbits_sailtype (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_system_segment_descriptor_attributesbits_sailtype r v)

def undefined_system_segment_descriptor_attributesbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def Mk_system_segment_descriptor_attributesbits (v : (BitVec 16)) : (BitVec 16) :=
  v

def undefined_call_gate_descriptorbits (_ : Unit) : SailM (BitVec 128) := do
  (undefined_bitvector 128)

def Mk_call_gate_descriptorbits (v : (BitVec 128)) : (BitVec 128) :=
  v

def _get_call_gate_descriptorbits_offset15_0 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _update_call_gate_descriptorbits_offset15_0 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _update_interrupt_trap_gate_descriptorbits_offset15_0 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 15 0 x)

def _set_call_gate_descriptorbits_offset15_0 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_offset15_0 r v)

def _get_interrupt_trap_gate_descriptorbits_offset15_0 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 15 0)

def _set_interrupt_trap_gate_descriptorbits_offset15_0 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_offset15_0 r v)

def _get_call_gate_descriptorbits_offset31_16 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 63 48)

def _update_call_gate_descriptorbits_offset31_16 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 63 48 x)

def _update_interrupt_trap_gate_descriptorbits_offset31_16 (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 63 48 x)

def _set_call_gate_descriptorbits_offset31_16 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_offset31_16 r v)

def _get_interrupt_trap_gate_descriptorbits_offset31_16 (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 63 48)

def _set_interrupt_trap_gate_descriptorbits_offset31_16 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_offset31_16 r v)

def _get_call_gate_descriptorbits_offset63_32 (v : (BitVec 128)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 95 64)

def _update_call_gate_descriptorbits_offset63_32 (v : (BitVec 128)) (x : (BitVec 32)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 95 64 x)

def _update_interrupt_trap_gate_descriptorbits_offset63_32 (v : (BitVec 128)) (x : (BitVec 32)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 95 64 x)

def _set_call_gate_descriptorbits_offset63_32 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_offset63_32 r v)

def _get_interrupt_trap_gate_descriptorbits_offset63_32 (v : (BitVec 128)) : (BitVec 32) :=
  (Sail.BitVec.extractLsb v 95 64)

def _set_interrupt_trap_gate_descriptorbits_offset63_32 (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 32)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_offset63_32 r v)

def _get_call_gate_descriptorbits_selector (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _update_call_gate_descriptorbits_selector (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 31 16 x)

def _update_interrupt_trap_gate_descriptorbits_selector (v : (BitVec 128)) (x : (BitVec 16)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 31 16 x)

def _set_call_gate_descriptorbits_selector (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_call_gate_descriptorbits_selector r v)

def _get_interrupt_trap_gate_descriptorbits_selector (v : (BitVec 128)) : (BitVec 16) :=
  (Sail.BitVec.extractLsb v 31 16)

def _set_interrupt_trap_gate_descriptorbits_selector (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 16)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_selector r v)

def undefined_call_gate_descriptor_attributesbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def Mk_call_gate_descriptor_attributesbits (v : (BitVec 16)) : (BitVec 16) :=
  v

def undefined_interrupt_trap_gate_descriptorbits (_ : Unit) : SailM (BitVec 128) := do
  (undefined_bitvector 128)

def Mk_interrupt_trap_gate_descriptorbits (v : (BitVec 128)) : (BitVec 128) :=
  v

def _get_interrupt_trap_gate_descriptorbits_ist (v : (BitVec 128)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 34 32)

def _update_interrupt_trap_gate_descriptorbits_ist (v : (BitVec 128)) (x : (BitVec 3)) : (BitVec 128) :=
  (Sail.BitVec.updateSubrange v 34 32 x)

def _update_interrupt_trap_gate_descriptor_attributesbits_ist (v : (BitVec 16)) (x : (BitVec 3)) : (BitVec 16) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_interrupt_trap_gate_descriptorbits_ist (r_ref : (RegisterRef (BitVec 128))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptorbits_ist r v)

def _get_interrupt_trap_gate_descriptor_attributesbits_ist (v : (BitVec 16)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _set_interrupt_trap_gate_descriptor_attributesbits_ist (r_ref : (RegisterRef (BitVec 16))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_interrupt_trap_gate_descriptor_attributesbits_ist r v)

def undefined_interrupt_trap_gate_descriptor_attributesbits (_ : Unit) : SailM (BitVec 16) := do
  (undefined_bitvector 16)

def Mk_interrupt_trap_gate_descriptor_attributesbits (v : (BitVec 16)) : (BitVec 16) :=
  v

