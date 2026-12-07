//! A bump allocator over a zero-initialised static arena (`.bss`), single-threaded; `dealloc` is a no-op.
//! Corpus liberty: the deployed verifier is `std` and uses the system allocator. A bump arena keeps every
//! allocation inside one static data object, so a Kraken state can own it in `dmem`.

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

const ARENA_BYTES: usize = 1 << 26;

#[repr(C, align(4096))]
struct Arena {
    bytes: UnsafeCell<[u8; ARENA_BYTES]>,
    next: UnsafeCell<usize>,
}

// SAFETY: the verifier is single-threaded.
unsafe impl Sync for Arena {}

static ARENA: Arena = Arena { bytes: UnsafeCell::new([0; ARENA_BYTES]), next: UnsafeCell::new(0) };

struct Bump;

// SAFETY: every returned block lies inside the arena, is aligned as asked, and is never handed out twice.
unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: single-threaded access to the cursor.
        let next = unsafe { &mut *ARENA.next.get() };
        let base = ARENA.bytes.get() as *mut u8;
        let start = (*next + layout.align() - 1) & !(layout.align() - 1);
        match start.checked_add(layout.size()) {
            Some(end) if end <= ARENA_BYTES => {
                *next = end;
                // SAFETY: `start + size <= ARENA_BYTES`.
                unsafe { base.add(start) }
            }
            _ => core::ptr::null_mut(),
        }
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[global_allocator]
static ALLOCATOR: Bump = Bump;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    // SAFETY: aborting does not access memory or return.
    unsafe { core::arch::asm!("ud2", options(noreturn, nomem, nostack)) }
}
