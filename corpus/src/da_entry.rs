//! `da_verify_cell(root, n_blobs, blob_idx, col_idx, cell, path)`: leanDA's sampling check, `lean_da::verify_cell`
//! (crates/lean_da/src/commit.rs). The crate itself is `std` and depends on the prover's NTT (`stable_pcs`,
//! `stable_primitives`) and `tracing` for encoding, which the check does not use, so the check and its two private
//! helpers are copied here VERBATIM (corpus liberty: copy instead of building `lean_da`), with the constants of
//! `crates/lean_da/src/lib.rs` and `crates/verifier/src/da.rs`. Returns 1 when the cell verifies, else 0.

#![no_std]
#![no_builtins]

extern crate alloc;

#[path = "bump.rs"]
mod bump;
#[path = "mem.rs"]
mod mem;
#[path = "mem_extra.rs"]
mod mem_extra;

use alloc::vec::Vec;
use keccak256::{Hash, OUT_LEN, hash, hash_pair};

// crates/verifier/src/da.rs and crates/lean_da/src/lib.rs
const LOG_BLOB_SYMBOLS: usize = 13;
const LOG_CELL_SYMBOLS: usize = 7;
const DA_MAX_ROWS: usize = 32;
const BLOB_SYMBOLS: usize = 1 << LOG_BLOB_SYMBOLS;
const CODEWORD_SYMBOLS: usize = 2 * BLOB_SYMBOLS;
const CELL_SYMBOLS: usize = 1 << LOG_CELL_SYMBOLS;
const CELLS_PER_ROW: usize = CODEWORD_SYMBOLS / CELL_SYMBOLS;
type Symbol = u128;
// crates/lean_da/src/commit.rs
const MERKLE_PATH_LEN: usize = (CELLS_PER_ROW.ilog2() + DA_MAX_ROWS.ilog2()) as usize;

// ---- verbatim from crates/lean_da/src/commit.rs ----
pub fn verify_cell(
    root: &Hash,
    n_blobs: usize,
    blob_idx: usize,
    col_idx: usize,
    cell: &[Symbol; CELL_SYMBOLS],
    path: &[Hash; MERKLE_PATH_LEN],
) -> bool {
    if n_blobs > DA_MAX_ROWS || blob_idx >= n_blobs || col_idx >= CELLS_PER_ROW {
        return false;
    }
    let mut position = CELLS_PER_ROW * blob_idx + col_idx;
    let mut node = hash(&as_bytes(cell));
    for sibling in path {
        node = if position.is_multiple_of(2) {
            hash_pair(&node, sibling)
        } else {
            hash_pair(sibling, &node)
        };
        position /= 2;
    }
    mix_in_count(&node, n_blobs) == *root
}

/// `H(tree_root ‖ n_blobs)`, the count a 32-byte little-endian word.
fn mix_in_count(tree_root: &Hash, n_blobs: usize) -> Hash {
    let mut count = [0; OUT_LEN];
    count[0] = n_blobs as u8;
    hash_pair(tree_root, &count)
}

/// Symbols as the bytes a digest takes: each little-endian.
fn as_bytes(data: &[Symbol]) -> Vec<u8> {
    data.iter().flat_map(|symbol| symbol.to_le_bytes()).collect()
}
// ---- end verbatim ----

/// # Safety
/// `root` 32 bytes, `cell` `CELL_SYMBOLS` 16-byte symbols (16-byte aligned) and `path` `MERKLE_PATH_LEN` hashes,
/// all readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn da_verify_cell(
    root: *const Hash,
    n_blobs: usize,
    blob_idx: usize,
    col_idx: usize,
    cell: *const [Symbol; CELL_SYMBOLS],
    path: *const [Hash; MERKLE_PATH_LEN],
) -> u64 {
    // SAFETY: the caller's contract.
    u64::from(unsafe { verify_cell(&*root, n_blobs, blob_idx, col_idx, &*cell, &*path) })
}
