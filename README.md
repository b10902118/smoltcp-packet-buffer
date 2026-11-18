# Extracted Packet Buffer

This independent crate contains the original `PacketBuffer` and `RingBuffer` implementations. It does not depend on smoltcp, compile its networking modules, or run its build script. The ring buffer now has Verus specifications and proofs; the packet buffer remains unverified.

### Build

```sh
cargo build
```

Cargo builds a library rooted at `src/lib.rs`, including `storage::packet_buffer`
and `storage::ring_buffer`. The default build is `no_std` without heap allocation;
it compiles only the `managed` dependency. Enable `alloc` for owned heap storage,
or `std` for standard-library support. The existing tests use vectors:

```sh
cargo test --features std
```

### Flux

Install flux globally (recommended because it needs to match your rust version)
https://flux-rs.github.io/flux/guide/install.html

```sh
cargo flux
```

### Verus

Download and extract the Verus release to `./.tools/verus-x86-linux/`:
https://github.com/verus-lang/verus/blob/main/INSTALL.md#1-download-the-binary-release

```sh
./scripts/verify.sh
# Also check allocation without std:
./scripts/verify.sh --features alloc
```

The script invokes `verus` directly for both crates on every run. It first
verifies and compiles `third_party/managed/src/lib.rs`, exporting its `.vir`
proof metadata, then verifies `src/lib.rs` against those fresh artifacts.
Temporary artifacts are removed when the script exits. Cargo's cache is not used.
Set `VERUS_BIN` to another release's `verus` executable to use that installation.
The script supports `--features alloc` and `--features std`; it does not interpret
Cargo's feature graph or build optional dependencies such as `defmt`.

`ManagedSlice` has a sequence view and checked dereference contracts (`4 verified`
with `alloc`/`std`). The parent crate reports **30 verified, 0 errors**: all ring
buffer method bodies plus a checked FIFO/wraparound client. `packet_buffer.rs`
is still ordinary, unverified Rust; the parent count does not mean it is verified.

The ring-buffer contracts include a representation invariant, a logical `Seq<T>`
view, exact copy counts, FIFO contents, preservation outside written regions,
and the effects of returned mutable references. Zero capacity is supported.
The callback APIs require callbacks to be callable on the supplied element/slice;
bulk callbacks must return a count no larger than their slice. These are explicit
preconditions for a non-panicking call. Dequeue callbacks may mutate retained
elements, so their contracts preserve only the region outside callback access.
Callback contracts currently describe queue state effects and mutation boundaries;
they do not describe the callback's generic `R`/`E` payload or relate that payload
to the callback's input contents. Thus they are weaker than a full functional
specification of callback invocation. The ordinary slice/element operations have
exact FIFO contents contracts.
`reset` proves an empty queue and stable capacity; the `Resettable` trait currently
has no value-level predicate describing what a reset element contains.

No ring-buffer body uses `assume`, `admit`, `external_body`, or an assumed method
specification. The proof depends on Verus/vstd's library models and the locally
verified `ManagedSlice` accessors. Not every `managed` method is verified.

Runtime changes made for verification:

- Index wrapping avoids `usize` addition overflow. Out-of-window offsets are
  checked before additions, including offsets as large as `usize::MAX`.
- Single-element and copying convenience methods use direct indexing/copying
  instead of callback delegation, retaining the same queue behavior. This avoids
  a Verus limitation on closures capturing mutable references.
- `reset` uses an indexed loop with invariants instead of a mutable iterator.
- The constructor documentation now correctly says that storage is retained;
  construction does not invoke `reset`.

The original 28 Rust tests pass, together with a large-offset regression test.
The verification client checks wraparound using only method contracts; it is
not a substitute for the quantified sequence contracts on the actual methods.
Verification defaults to `std` plus `alloc`; `--features alloc` also passes.
Borrowed-only Verus verification remains limited by feature-gated enum macro
expansion, although the ordinary no-allocation Cargo build still compiles.

### Diffs

```diff
--- src/storage/mod.rs
+++ packet-buffer/src/storage/mod.rs
@@ -5,11 +5,9 @@
 or `alloc` crates being available, and heap-allocated memory.
 */

-mod assembler;
 mod packet_buffer;
 mod ring_buffer;

-pub use self::assembler::Assembler;
 pub use self::packet_buffer::{PacketBuffer, PacketMetadata};
 pub use self::ring_buffer::RingBuffer;

```

`mod assembler;` includes the separate assembler implementation, and the removed `pub use` exposes its type to callers. Neither buffer depends on that module. All buffer exports, error types, and the `Resettable` trait remain unchanged.
