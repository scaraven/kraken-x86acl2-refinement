//! `leanvm_verify(bytecode, bytecode_len, public_input, proof, proof_len)`: the deployed `verifier::verify_execution`
//! (crates/verifier, ported to `no_std` + `alloc` by patches/verifier-no_std.sh) on the crate's own byte encodings;
//! returns 1 when the proof verifies, else 0.

#![no_std]
#![no_builtins]

extern crate alloc;

#[path = "bump.rs"]
mod bump;
#[path = "mem.rs"]
mod mem;
#[path = "mem_extra.rs"]
mod mem_extra;

use verifier::{Bytecode, Proof, verify_execution};

/// # Safety
/// `bytecode` holds `bytecode_len` words, `public_input` 32 bytes and `proof` `proof_len` bytes, all readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanvm_verify(
    bytecode: *const u64,
    bytecode_len: usize,
    public_input: *const [u8; 32],
    proof: *const u8,
    proof_len: usize,
) -> u64 {
    // SAFETY: the caller's contract.
    let (bytecode, public_input, proof) = unsafe {
        (
            core::slice::from_raw_parts(bytecode, bytecode_len),
            &*public_input,
            core::slice::from_raw_parts(proof, proof_len),
        )
    };
    let Ok(bytecode) = Bytecode::new(bytecode) else { return 0 };
    let Some(proof) = Proof::from_bytes(proof) else { return 0 };
    u64::from(verify_execution(&bytecode, public_input, &proof).is_ok())
}
