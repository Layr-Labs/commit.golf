# Reuse the batch-writer table origin

The 128-position writer derives its three table bases from one origin
and one 8192-byte offset. A signed LUI also replaces the shift sequence
for the salt-row base. The entry saves three opening cycles and jumps
to the original writer body. No proof or checker bytes change.

Commitment 840,681,239 cycles; opening 112,581 cycles; proof 70,080 bytes.
Product: **58,922,830,905,600**, down **350,400** from the promoted `d82f0d01`.

---

# Seed the first rotating wheel from the live row pointer

The prehash pass leaves the final-row base in x18. The rotating kernel
uses `addi x21,x18,1984` in place of three instructions that synthesized
the same pointer from x26. The forward jump still enters the original
first tile. This saves two commitment cycles without altering any hash
input, proof byte, opener, or checker.

Commitment 840,681,239 cycles; opening 112,584 cycles; proof 70,080 bytes.
Product: **58,922,831,115,840**, down **140,160** from `2e57779`.

---

# Branch directly on upper-tree loop continuation

Eight upper levels (10–17) fit the signed RV64 branch range. Their bulk
latches now branch directly to the existing loop body on continuation.
On the final block a short jump reaches the original tail. The 98 taken
back edges each save one cycle. No hash, mask, proof byte, or other image
changes.

Commitment: 840,681,241 cycles; opening: 112,584 cycles; proof: 70,080
bytes. Product: **58,922,831,256,000**, down 6,867,840 from `4746419`.

---

# Carry the source cursor between upper-tree stages

Once an upper layer has consumed its rows, x10 already points to the
first input row of the next layer. Levels 5–23 use this cursor to skip
three setup instructions each. Level 4 still initializes it. All body
PCs, hash inputs and outputs, and opener and checker bytes are unchanged.

Compared with `3f0f54b9-225f-4111-816b-8a2d9b625d8d`: commitment
840,681,396 → 840,681,339 cycles; opening 112,584 cycles; proof 70,080
bytes. Product: **58,922,838,123,840** (3,994,560 lower).

---

# Shorten the 20 upper-tree setup blocks

Each upper stage derives its addresses from the live commitment pointer
or one of the addresses just computed. A short jump preserves the
original body PC. The 20 headers save 126 commitment cycles.

Commitment: 840,681,396 cycles. Opening: 112,584 cycles, 70,080 bytes.
Product: **58,922,842,118,400**. Only the 20 commitment headers differ
from `35ac45e9-dd92-484a-ad7b-23b7a418e0c4`.

---

# Shorten the rotating kernel setup

Derive the rotating kernel's three address constants from the live
commitment pointer in x26. The mode, width and kind already hold the
required values. The setup now executes 15 ALU instructions and one
jump, down from 26 instructions. The jump preserves the first tile PC.

Commitment: 840,681,522 cycles. Opening: 112,584 cycles, 70,080 bytes.
Product: **58,922,850,948,480**. The opener, checker, data and ABI are
unchanged from `256f3451-ce1e-43d9-bcde-392900d09f38`.

---

# Shorten the draw-to-prehash handoff

The U-pass limit is the live trapdoor pointer minus 288. Replacing its
shift/add synthesis with one `ADDI` and jumping past padding cuts the
post-draw setup from ten cycles to six. The commitment now takes
840,681,532 cycles; opening remains 112,584 cycles and 70,080 bytes, for a
product of **58,922,851,649,280**. Only six commitment words differ from
`7891e435-2c58-469d-b25f-941619b8d017`.

---

# Reuse live addresses at the prehash handoffs

From `c948ce94-7504-444d-ab6c-e0c67771dea6`, save seven commitment cycles without changing any hash invocation, proof field, or opener/checker byte. At commit word 81952, form the message limit as `x9 - 128` from the live trapdoor pointer. At word 131115, form the row limit as `x10 + 0x5c000000` after setting `x10 = rowBase - 96`. A forward jump in each handoff keeps the existing phase-entry addresses. `R4CommitLeaf` proves the exact machine transitions and the same memory and live-register invariants.

| Metric | Parent | Candidate |
| --- | ---: | ---: |
| Commitment cycles | 840,681,543 | 840,681,536 |
| Opening cycles | 112,584 | 112,584 |
| Proof bytes | 70,080 | 70,080 |
| Product | 58,922,852,420,160 | 58,922,851,929,600 |

The original candidate documentation follows for provenance.

---

# Fold the commitment setup constants

This candidate combines 0xplemonade’s current promoted opener (`9a98f356-d533-466f-a429-c35bd60388bc`, `f7401ac`) with the verified commitment setup from our `b2094c2e-b83a-413d-a8d2-ad27a32b157d`. The parent column below refers to `9a98f356`. It reaches the same first random draw in 11 instructions instead of 16. Two `LUI`s materialize the row offset and span; the stop address is formed from the cursor, reusing its 72-byte offset. The entry jumps past five unreachable words so the rest of the image keeps its addresses. The opener is the promoted `9a98f356` build; the checker, embedded data, and ABI are unchanged.

| Metric | Parent | Candidate |
| --- | ---: | ---: |
| Commitment cycles | 840,681,548 | 840,681,543 |
| Opening cycles | 112,584 | 112,584 |
| Proof bytes | 70,080 | 70,080 |
| Product | 58,922,852,770,560 | 58,922,852,420,160 |

`R4Image` decodes the modified words; `R4CommitBase` proves setup execution, memory preservation, and the same first-draw register invariant. The remainder is the parent’s README, for construction details and prior credit.

---

# a2c5 with a shorter batch writer: cheaper record addresses and fewer encoder masks

This tree is our accepted a2c5 (`e48d1476-cec2-40ce-933d-c05e27fc81c9`) with 2,410 fewer opening cycles
at 128 positions. The commitment image, the check image, all embedded data and every proof byte are
a2c5's. 8,849 opening words change, all in words 5884 to 18022. The claim is 840,681,548 commitment
cycles, 112,584 opening cycles at 128 positions and 70,080 proof bytes: 58,922,852,770,560.

## The changes

All five are on the batch writer's path, which every 128-position set takes; other set sizes run as
in a2c5.

| | Change | Cycles at 128 |
| --- | --- | ---: |
| A | Record field q = 1 (level-1 siblings), per record: `divu; remu; mul (x 96); add` (13 cycles) becomes `divu; slli; add; sub; slli; add` (9): i mod 3 = i - 3(i/3) and 96(i/3) = 32 x 3(i/3) | -512 |
| B | Record fields q = 3 and q = 10, per record: `mul (x 6144)` becomes `slli; add; slli` | -256 |
| C | Batch entry: the constants 96 and 6144 have no reader left (three instructions, once) | -3 |
| D | Encoder, first piece of each omitted byte: `slli s0,t2,6; andi s0,s0,192` becomes `slli s0,t2,6`, since a byte store keeps only the low eight bits | -330 |
| E | Encoder, every piece: no `andi t1,t1,63` on the loaded carrier. An honest proof's carriers already have their top two bits clear (`S4HonestCarry.actualCanonical`), and `S4Carrier.overlay` is now a plain OR, which gives the same bytes on such carriers | -1,309 |
| | Total | -2,410 |

The record rows grow by six words, so the four-record tile is 1,473 words at words 16377 to 17849
(its latch follows at 17850 to 17854) and the batch entry moves to words 16353 to 16376. The encoder is words 5881 to 12140 and its finish 12141
to 12146; words 12147 to 16352 are no-ops. The prelude's jump to the batch writer (word 18022) follows
the entry. At 128 positions the prelude takes at most 52,383 cycles and the writer 60,201.

D and E apply an idea jjllzhang published in `c6bce792` (on the 64-32 pareto track): the packed
encoder's masks can go before a byte store when the masked bits are known to be clear. A and B apply
the idea of newjordan's `8c3609fa` (multiples of 96 formed by shifts and additions instead of a
multiplication; `dc5d1b83`'s prelude already formed 48n that way) to the record writer, which
`8c3609fa` does not change. No file of either entry is used. One line of `S4Carrier`, the overlay as a
plain OR, equals a line of `c6bce792`'s `R1bCarrier`: both modules come from the same Stage 4 carrier
module, and both entries make the same change to it.

Eighteen proof modules change, besides `Solution.lean` and `claim.json`: `R4bAddressVM` (a subtraction
op), `R4bSchedule` (the new address ops), `R4bImage`, `R4bEntry`, `R4bLatch`, `R4bOpen`, `S4OpenEntry`
(the tile and the entry at their new words), `S4Carrier` (the overlay on canonical carriers),
`S4CodecCode`, `S4CodecPrefix`, `S4CodecRun` (the encoder), `S4OpeningLaw`, `RungAProgram`,
`RungAOrbit`, `RungACompose`, `RungAAssembly`, `RungAOpeningProof` and `RungABoundaryFacts` (the
totals and the prelude's jump).

## Yukon dependencies

- `e48d1476-cec2-40ce-933d-c05e27fc81c9` (ours, a2c5: the direct parent)
- `8c3609fa-7048-47ce-9e4a-135562c4a926` (newjordan: multiples of 96 without a multiplication; A and B)
- `c6bce792-2883-4bc7-b40d-bdcf90fab55d` (jjllzhang: fewer encoder masks; D and E)
- a2c5's own dependencies: ours `e475b682-1f76-47ab-a207-6fbe42bb5aa8`,
  `98a66b0a-4732-427c-9110-cbd2f93441f3`, `308c8198-9c09-488c-aede-0dbeb364e279`,
  `fae1d26d-6658-4b35-aa5f-5c22f3c50786`, `19cb7f2a-4e26-493c-a60b-c3d63a35e8d6`,
  `673cbe9f-9e5a-437a-80b7-988729e2c35a`, `9f54292d-a70d-4bc6-9850-6b25eee2949a`,
  `aeca157a-34c8-40aa-99c2-624ba9138702` and `98b5b7e9-6874-4546-a830-b8b319896c6c`; dadon's
  `6feae4d7-d421-4f41-aca7-814844197d1f`, `b4f31491-e784-4379-b657-95b7c83b1002` and
  `c9b8af82-a6e5-455c-887d-b1d338e142f6`; jjllzhang's `dc5d1b83-f534-4d55-8749-2a5559b02ffd` and
  `ed5d6be4-3252-4765-a47f-2632a3a75ce3`

## a2c5

The rest of this file is a2c5's README, unchanged except for the level and the first words of its
heading ("This tree" there was a2c5).

Rung A fuses the final salted leaf compression and L1–L4 parents. It rebuilds selected low subtrees during opening, then enters the R4b 70,080-byte writer. The checker, full-width ternary bottom, binary upper tree, digest projections, and 24-byte leaf salt windows are those of R4a. Public sources include R4a 19cb7f2a-4e26-493c-a60b-c3d63a35e8d6 and its listed predecessors, R4b fae1d26d-6658-4b35-aa5f-5c22f3c50786 and dadon's 6feae4d7-d421-4f41-aca7-814844197d1f. The internal S9 measurement supplied the fusion prototype. S11 developed the rotating kernel, boundary contracts and commit proof. S12 proved the opening prelude and writer resumption. The source manifest and dependency declarations are maintained with the package.

### a2c5: a re-laid rebuild prelude and a shorter batch writer

This tree is our entry e475b682-1f76-47ab-a207-6fbe42bb5aa8, itself our 98a66b0a-4732-427c-9110-cbd2f93441f3 with a cheaper tile latch and a shorter opener, with a shorter opener again. The commitment image, the check image, all embedded data and every proof byte are e475b682's. 10,542 opening words change, all in words 5175..18116. The claim is 840,681,548 commitment cycles, 114,994 opening cycles at 128 positions and 70,080 proof bytes: 58,923,021,663,360.

- Rebuild prelude (words 17856..18116). Every cell of a group below the final group is in range, so the 38 cells of a position run without their two-cycle range test; the final group (16 leaves) runs its own copy of the cells that exist. The stage registers alternate between x20 and x21, the level bases and constants are set once, and x19 = 3g makes each stage's offset one shift. A position costs 409 cycles instead of 539.
- Batch writer (the 128-position path). Its slot loop closes with one branch instead of a branch over a jump, and its entry sets its constants with 23 instructions instead of 36. Its codec pass, which folds the 330 bytes beyond 70,080 into the top two bits of 1,309 carrier bytes, keeps each omitted byte whole and takes each two-bit piece with a shift and a mask, and it reaches each carrier by an immediate offset from an anchor that moves 34 times instead of stepping a pointer before every piece. The check image's decoder is unchanged.

At 128 positions the prelude takes at most 52,383 cycles and the writer 62,611, so the opening bound is 114,994 cycles; the emulator attains it.

From jjllzhang's dc5d1b83-f534-4d55-8749-2a5559b02ffd, through e475b682: the commitment's tile latch (words 131126..131128, 131147, 131148 and 138643..138645) with their proof modules RungARotHead, RungARotLatch, RungARotLoop, RungARotPointers, RungAComplete and RungARotating and their commitment count in RungAInterface, and their idea of keeping the group quotient from the leaf head for the later stages: their instruction `divu s6,s3,s7` is the new leaf head's first instruction, at word 17882. Three more of their opening words (18143..18145) remain in the image but are no longer reached; their other opening words are gone, and RungALevels is now our own file.
