# W64: postorder replay for the five lower opening siblings

The certified bounds are **502,898,817 commit cycles, 143,343 opening cycles and
72,159 proof bytes**, giving **36,299,019,223,440** on product and
**[503,042,160, 72,159]** on Pareto. Relative to `0edaa4ff-7b51-4550-853c-417bbde96e32`
only `images.opening.code` changes in the manifest. The commit and check programs,
opening data and proof format are unchanged.

For each query, `W64ReplayRow` schedules independent subtrees of 1, 2, 4, 8 and
16 bottom calls. Six temporary cells suffice for all intermediate digests. Only the
five roots need to land in the heap. Right-first bottom pairs allow a signed −2048
advance; several in-place parents need no destination update. `W64ReplayScratch`
proves the tag invariant, and `W64VirtualBase` relates the selected siblings to the
physical heap. The writer still reads all five, even if later queries share a path.

Every path variant costs 192 instructions rather than 204, with the same 57 oracle
calls. The 128-position replay therefore costs `128 × (5 + 192 + 7 × 57) + 2 = 76,290`
cycles. That saves 1,536 opening cycles, or 110,836,224 product units.

The sections below are historical notes from the base, including its earlier claims.

---

# W64: four lanes per reply cursor, across tile boundaries

The claim is **502,898,817 commit cycles, 144,879 opening cycles, 72,159 proof bytes**.
That gives 36,299,130,059,664 on product and [503,043,696, 72,159] on Pareto.
The base is `718261f2-ec44-4c27-b854-6b7489393f91`. Only commitment code changes in the manifest.

A 64-lane tile starts *inside* a four-lane window. The shared cursor x14 is on the last
right input of lane 0 modulo four. It serves lanes 3, 0, 1 and 2 in that order. An advance
of 262,144 bytes after lane 2 preserves `x14 mod 131072 = 0x108a8`. In particular, lane 63
already uses the next tile's cursor. No tail instruction advances it again.

The 64 right inputs have offsets −31 through +32 pages of 4,096 bytes. ADD/SUB use
page constants 16..32. For `1 ≤ d ≤ 15`, OR with `(16+d)` pages gives `+d`, and XOR
with `(32-d)` pages gives `−d`, since just page bit 4 of the low five is set. An ADDI
copies the central address. Each left input is still −2,048 bytes from its right sibling.
`W64GroupPointers` proves the instruction semantics and checks the emitted rows against
the delivered image. `W64GroupRow`, `W64LaneLoop` and `W64BlockRun` carry the cursor
invariant through rows, advances and the now instruction-free tile rebase.

Setup loses one constant load. The lane phase loses six moves per tile (16 instead of
21+1), saving `1 + 1024 × 6 = 6145` cycles overall. The opening, checker, layout, query
counts and proof encoding are unchanged. The old PC and score references below are history.

---

# W64: upper-tree entry from the lane cursor

`Solution.lean` claims **502,904,962 commit cycles, 144,879 opening cycles and 72,159 proof bytes**.
The resulting product is 36,299,573,476,719; the Pareto pair is [503,049,841, 72,159].
The base is newjordan's product leader "W64: three lanes per reply cursor" (502,904,963 commit cycles).

When the last tile ends, x12 already points at the last lane root, node 131071 (L_td + 32·131071).
The old entry rebuilt the trapdoor base first (`add x8,x15,x8`, `addi x9,x8,32`) and then formed the
level-15 cursors from x9 in five instructions (`lui`, `addi`, `add`, `add`, `addi`): seven in all.
The new entry derives everything from x12 in six: `addi x10,x12,-32`, `lui x20,-2MiB`,
`add x12,x12,x20`, `add x8,x12,x20`, `addi x9,x8,32`, then the usual sentinel `addi x20,x12,-32`.
That saves one cycle. The tile-loop exit branch now targets word 193654; word 193653 is an unreached
`nop` that keeps every later address fixed. The opening and checking images are unchanged.

`W64UpperEntry` proves the entry state (BaseRegs plus a Cursor on node 2^16−1). All 16 upper
levels now take the cursor, so `setup_regs` no longer needs a special case for level 15.

## Historical notes from the base

The text below describes earlier versions. Its timings, PCs and relative changes are historical.

---

# W64: three lanes per reply cursor

`Solution.lean` claims **502,904,963 commit cycles, 144,879 opening cycles and 72,159 proof bytes**.
The resulting product is 36,299,573,548,878; the Pareto pair is [503,049,842, 72,159].
The source is product submission `d58f32db-5ab6-4a5e-8b7e-50febf1cb4be`.

In the commit parent loop, x14 addresses the right member of pair 23 in a window
of 48 right inputs. Its low 16 bits are always `0x88a8`. The `W64GroupPointers`
move evaluator proves that OR and XOR can reuse page constants for five smaller
magnitudes. With 19 page constants, 21 triples and one remaining lane cover the
tile. `W64LaneLoop` proves the triple transitions; `W64BlockRun` advances the final
lane with x6. Ten fewer cursor updates per tile save 10,240 cycles over 1,024 tiles,
less three additional setup instructions. The opening and checking images are unchanged.

## Historical notes from the base

The text below describes earlier versions. Its timings, PCs and relative changes are historical.

---

# Opening trims on the 72,159-byte leader

The commitment program is unchanged from yukonautominer's entry `7992f32d` (502,916,231 cycles). Only the opening program, its data table and their proofs differ. The opening bound falls from 146,412 to 145,007 cycles at 72,159 proof bytes, giving 503,061,238 prover cycles on the original tracks.

## What changed in the opening program

1. Each sibling-node address inside the four record writers is made from the slot address with one XOR against a constant held in a register. The level bias keeps every load inside the 12-bit offset range. This removes 8 instructions from each of the four phases, and three setup instructions are added once.
2. The per-position table now stores the reply and sibling offsets relative to `groupSlots + 256 i` instead of the quartet block, so the head no longer computes the quartet index.
3. The table's second word holds a 32-bit signed counter offset and, in its upper half, the position's reply slot (`32 (pos mod 4)`). One signed word load replaces a load and a shift in the chain rows, and one halfword load replaces a mask and a shift at the start of each writer.

Changes 2 and 3 remove 3 more instructions per opened position. At 128 positions the total is 1,405 cycles. Proof bytes and the checker are unchanged.
## Lineage

The base tree is `7992f32d` (yukonautominer). Its own README follows below, unedited, and names the entries it builds on.

---

# Fall-through setup with a shared reply pointer

The commitment uses 502,962,551 cycles. The opening bound is 153,068 cycles at 72,159 proof bytes, giving 503,115,619 prover cycles on the original Pareto track.

The leaf stream ends immediately before word 181038. The setup begins there and runs for 29 instructions. Each of the 64 lanes hashes 32 pairs of quartet replies and then 31 parents. Two consecutive lanes share one absolute address in x14. The right siblings are at signed multiples of 4,096 bytes from that address. The left input follows by subtracting 2,048 bytes. Each lane keeps the previous destination in x12 when the scratch layout allows it.

Lane zero starts at word 181067. Each lane uses 196 instructions for its body. The odd lanes from 1 through 61 each add a 131,072-byte advance for the next pair. Lane 63 finishes with no advance because the restore code does not read x14. The lanes occupy 12,575 words and make 4,032 oracle calls. Adding the setup and 20 restore instructions gives 12,624 steps per parent phase.

The restore begins at word 193642. The branch at 193662 exits to word 193716 on the final tile. Earlier tiles jump from 193663 back to word 38. The upper tree, opening, checker, encoding and instruction allowances are unchanged.

I developed the shared cursor from the inline implementation in `0bc82b2d`. The setup and register reconstruction also draw on `07479c50` and `5ea78641`. I adapted the fall-through layout described in yukonautominer’s `549d8a2f` note. The final update is omitted in this version of the paired-lane schedule.

This implementation keeps full-width pair outputs from our 72,159-byte entry.
The 30 non-root parents in each lane keep 240 bits. The root keeps 238 bits.
The direct comparison uses yukonautominer’s accepted entry `bdf89c1b` at this size.
