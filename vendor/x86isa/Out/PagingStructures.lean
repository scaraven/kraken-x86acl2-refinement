import Sail
import Out.Defs
import Out.SpecializationV1
import Out.FakeReal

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

def undefined_ia32e_page_tablesbits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_ia32e_page_tablesbits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_pde_2mb_pagebits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_pde_pg_tablebits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_pdpte_1gb_pagebits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_pdpte_pg_dirbits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _update_ia32e_pml4ebits_ps (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_ia32e_page_tablesbits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_ps r v)

def _get_ia32e_pde_2mb_pagebits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_ia32e_pde_pg_tablebits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_ia32e_pdpte_1gb_pagebits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_ia32e_pdpte_pg_dirbits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _get_ia32e_pml4ebits_ps (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_ia32e_pde_2mb_pagebits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_ps r v)

def _set_ia32e_pde_pg_tablebits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_ps r v)

def _set_ia32e_pdpte_1gb_pagebits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_ps r v)

def _set_ia32e_pdpte_pg_dirbits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_ps r v)

def _set_ia32e_pml4ebits_ps (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_ps r v)

def _update_ia32e_page_tablesbits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pde_2mb_pagebits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pde_pg_tablebits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pdpte_1gb_pagebits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pdpte_pg_dirbits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pml4ebits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _update_ia32e_pte_4k_pagebits_r_w (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_ia32e_page_tablesbits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_r_w r v)

def _get_ia32e_pde_2mb_pagebits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_ia32e_pde_pg_tablebits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_ia32e_pdpte_1gb_pagebits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_ia32e_pdpte_pg_dirbits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_ia32e_pml4ebits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _get_ia32e_pte_4k_pagebits_r_w (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _set_ia32e_pde_2mb_pagebits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_r_w r v)

def _set_ia32e_pde_pg_tablebits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_r_w r v)

def _set_ia32e_pdpte_1gb_pagebits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_r_w r v)

def _set_ia32e_pdpte_pg_dirbits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_r_w r v)

def _set_ia32e_pml4ebits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_r_w r v)

def _set_ia32e_pte_4k_pagebits_r_w (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_r_w r v)

def _get_ia32e_page_tablesbits_reference_addr (v : (BitVec 64)) : (BitVec 40) :=
  (Sail.BitVec.extractLsb v 51 12)

def _update_ia32e_page_tablesbits_reference_addr (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_ia32e_page_tablesbits_reference_addr (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_reference_addr r v)

def _update_ia32e_page_tablesbits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pde_2mb_pagebits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pde_pg_tablebits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pdpte_1gb_pagebits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pdpte_pg_dirbits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pml4ebits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _update_ia32e_pte_4k_pagebits_u_s (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_ia32e_page_tablesbits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_u_s r v)

def _get_ia32e_pde_2mb_pagebits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_ia32e_pde_pg_tablebits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_ia32e_pdpte_1gb_pagebits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_ia32e_pdpte_pg_dirbits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_ia32e_pml4ebits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _get_ia32e_pte_4k_pagebits_u_s (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _set_ia32e_pde_2mb_pagebits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_u_s r v)

def _set_ia32e_pde_pg_tablebits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_u_s r v)

def _set_ia32e_pdpte_1gb_pagebits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_u_s r v)

def _set_ia32e_pdpte_pg_dirbits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_u_s r v)

def _set_ia32e_pml4ebits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_u_s r v)

def _set_ia32e_pte_4k_pagebits_u_s (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_u_s r v)

def _update_ia32e_page_tablesbits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pde_2mb_pagebits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pde_pg_tablebits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pdpte_1gb_pagebits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pdpte_pg_dirbits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pml4ebits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _update_ia32e_pte_4k_pagebits_xd (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 63 63 x)

def _set_ia32e_page_tablesbits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_page_tablesbits_xd r v)

def _get_ia32e_pde_2mb_pagebits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_ia32e_pde_pg_tablebits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_ia32e_pdpte_1gb_pagebits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_ia32e_pdpte_pg_dirbits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_ia32e_pml4ebits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _get_ia32e_pte_4k_pagebits_xd (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 63 63)

def _set_ia32e_pde_2mb_pagebits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_xd r v)

def _set_ia32e_pde_pg_tablebits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_xd r v)

def _set_ia32e_pdpte_1gb_pagebits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_xd r v)

def _set_ia32e_pdpte_pg_dirbits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_xd r v)

def _set_ia32e_pml4ebits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_xd r v)

def _set_ia32e_pte_4k_pagebits_xd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_xd r v)

def undefined_ia32e_pml4ebits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_ia32e_pml4ebits_pdpt (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_ia32e_pml4ebits_pdpt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pml4ebits_pdpt r v)

def undefined_ia32e_pdpte_1gb_pagebits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_ia32e_pdpte_1gb_pagebits_page (v : (BitVec 64)) (x : (BitVec 22)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 30 x)

def _update_ia32e_pde_2mb_pagebits_page (v : (BitVec 64)) (x : (BitVec 31)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 21 x)

def _update_ia32e_pte_4k_pagebits_page (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_ia32e_pdpte_1gb_pagebits_page (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 22)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_page r v)

def _set_ia32e_pde_2mb_pagebits_page (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 31)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_page r v)

def _set_ia32e_pte_4k_pagebits_page (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_page r v)

def _get_ia32e_pdpte_1gb_pagebits_pat (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _update_ia32e_pdpte_1gb_pagebits_pat (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _update_ia32e_pde_2mb_pagebits_pat (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 12 12 x)

def _update_ia32e_pte_4k_pagebits_pat (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_ia32e_pdpte_1gb_pagebits_pat (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_pat r v)

def _get_ia32e_pde_2mb_pagebits_pat (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 12 12)

def _get_ia32e_pte_4k_pagebits_pat (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _set_ia32e_pde_2mb_pagebits_pat (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_pat r v)

def _set_ia32e_pte_4k_pagebits_pat (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_pat r v)

def _get_ia32e_pdpte_1gb_pagebits_pkey (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 62 59)

def _update_ia32e_pdpte_1gb_pagebits_pkey (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 59 x)

def _update_ia32e_pde_2mb_pagebits_pkey (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 59 x)

def _update_ia32e_pte_4k_pagebits_pkey (v : (BitVec 64)) (x : (BitVec 4)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 62 59 x)

def _set_ia32e_pdpte_1gb_pagebits_pkey (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_1gb_pagebits_pkey r v)

def _get_ia32e_pde_2mb_pagebits_pkey (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 62 59)

def _get_ia32e_pte_4k_pagebits_pkey (v : (BitVec 64)) : (BitVec 4) :=
  (Sail.BitVec.extractLsb v 62 59)

def _set_ia32e_pde_2mb_pagebits_pkey (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_2mb_pagebits_pkey r v)

def _set_ia32e_pte_4k_pagebits_pkey (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 4)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pte_4k_pagebits_pkey r v)

def undefined_ia32e_pdpte_pg_dirbits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_ia32e_pdpte_pg_dirbits_pd (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_ia32e_pdpte_pg_dirbits_pd (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pdpte_pg_dirbits_pd r v)

def undefined_ia32e_pde_2mb_pagebits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def undefined_ia32e_pde_pg_tablebits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def _update_ia32e_pde_pg_tablebits_pt (v : (BitVec 64)) (x : (BitVec 40)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 51 12 x)

def _set_ia32e_pde_pg_tablebits_pt (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 40)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_ia32e_pde_pg_tablebits_pt r v)

def undefined_ia32e_pte_4k_pagebits (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

