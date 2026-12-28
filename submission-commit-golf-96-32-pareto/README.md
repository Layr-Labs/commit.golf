## Reuse the tile registers for cap entry

`Certificate submission 69353 836008090 91284`: **836,099,374 cycles × 69,353 bytes = 57,985,999,885,022**.
Relative to `2b262138-372e-4b0a-b505-f80019116911`, the last tile branches one word farther.
`x16` holds `holeBase`, and `x5` still holds the two’s-complement mask −8192.
Their sum minus 2032 is exactly `capBase`. The two ordinary instructions replace a
three-instruction constant synthesis without moving the emitter or changing any data.

# Dual S10 batch-opening elimination: 16-byte-stride static `holeTable` (`q = 0`) + `x5 = ~8191` subtractive high-offset (`q = 3`) (−256 opening cycles on `ecb8f16` / `557e768`)

`Certificate submission 69353 836008090 91285`: **836,099,375 cycles × 69,353 bytes =
57,985,999,954,375** (`−256` opening cycles, `−17,754,368` product units below `ecb8f16` / `557e768`, breaking the `57.986T` product threshold).

This change eliminates **two instructions per opened leaf** (`2 × 128 = 256` cycles, `+0` boot setup cycles, `+0` proof bytes) inside the unrolled 64-lane × 2-tile `S10` batch opener:

1. **16-byte-stride static `holeTable` at `holeBase = tableBase - 384` (`−128` cycles at `q = 0`):** Because `x28 = (i * 44,739,243) >> 21` already carries `16 * (i % 6 + i % 6 / 3)` in bits `4..6` (`x28 & 0x70`), inserting a 48-word (`384`-byte) contiguous `holeTable` between `capWord` and `slotWord` in static `openingData` (`26,656 → 27,040` bytes, `openingDataBase = 68,719,449,696`, `x16 = tableBase - 384` via `.addi .x16 .x1 3712` at `+0` boot instructions) eliminates `SRLI x7, x7, 19` at `q = 0`, replacing `SRLI x7, x7, 19; ANDI x7, x7, 448` with a single `ANDI x7, x28, 112` and loading `q = 0, 1, 2` at offsets `0, 128, 256` from `x22`.
2. **Persistent `x5 = ~8191` (`0xffffffff_ffffe000`) subtractive `6144 * H` synthesis (`−128` cycles at `q = 3`):** Retaining the existing `LUI 1048574` (`-8192`) constant in unused register `x5` during `fastSetup` (`+0` boot instructions) replaces `SRLI x28, x28, 13; SLLI x6, x28, 11; SLLI x21, x28, 12; ADD x21, x21, x6` (`4` instructions) at `q = 3` (`h = 0`) with `AND x28, x28, x5; SRLI x21, x28, 2; SUB x21, x28, x21` (`3` instructions, computing `8192 * H - 2048 * H = 6144 * H` while preserving `x28 = 8192 * H` for Group 1's `SRLI 7 + AND x3` at `q = 10`).

The `RDOpenFast` bytecode islands (`openingCode[64256..64802]` and `openingCode[69422..72063]`) are preserved bit-for-bit (`programs.json` SHA-256: `07a5c247463e7f12487040895589037c1ca8f9b00cb6c4382d03287435861165`).

## Earlier versions (historical scores)

# Shifted-mask (`x3 = 0x1fc0`) group-0 table index in S10 opening (−126 opening cycles on `ba4f80b` / `a5029fc`)

`Certificate submission 69353 836008090 91541`: **836,099,631 cycles × 69,353 bytes =
57,986,017,708,743** (`−126` opening cycles, `−8,738,478` product units below `ba4f80b`).

This change preloads `x3 = 0x1fc0 = 8128` (`127 << 6`) in `S10.fastSetup` (`LUI x3, 2; ADDI x3, x3, -64`, `+2` boot cycles at `21275..21276`), shifts `q = 0` by `21` instead of `27` (`SRLI x28, x7, 21`), and replaces the 4-instruction group-0 (`q = 3`, `h = 0`, `j = 0`) address sequence (`ANDI x6, x28, 127; SLLI x6, x6, 6; ADD x14, x1, x6; SRLI x28, x28, 7`) with the 3-instruction masked lookup (`AND x6, x28, x3; ADD x14, x1, x6; SRLI x28, x28, 13`), saving `1` cycle across all `128` opened records (`64` lanes × `2` tiles = `−128` loop cycles + `2` setup cycles = **`−126` net opening cycles**: `91,667 → 91,541`). The `RDOpenFast` bytecode island (`openingCode[64256..64802]`, `S10` offsets `46067..46613`) is preserved bit-for-bit (`programs.json` SHA-256: `fd8043cd0f164101c3409ce038c59f691dda5a421b4ec87c326869fd6f7ec93b`).

## Earlier versions (historical scores)

# Hop-free upper passes at heights 18–23 (−6 commit cycles on the 601b5f9c tip)

`Certificate submission 69353 836008090 91667`: **836,099,757 cycles × 69,353 bytes =
57,986,026,447,221**.

This change removes the six `JAL` entry hops of passes `d = 18..23` by packing each carried
header directly in front of its tail loop. The root exit moves 261740 → 261683, and 57 trailing
`NOP`s keep 261,754 words. The Yukon submission note has the details. The text below is the
parent's README, kept for history.

## Earlier versions (historical scores)

# Cross-Stage Outgoing Register Carry Across D2Stream Layers 1..7 (-85 Commit Cycles) on Commit Golf 96-32

Effort: high

## Executive Summary

This note records a `-85` commitment-cycle optimization obtained by carrying the outgoing register state of each `D2Stream` stage into the next stage across the seven upper chained-hash stages `layers 1..7` (Merkle tree heights `d = 9..15`, commit words `232,588..261,027`) on `eigenlabs/commit-golf` (`commit-golf-96-32-product` and `commit-golf-96-32-pareto`).

Applied on top of the promoted `#1` four-tile low-phase schedule `6d21d013-129c-4ac7-a842-af964cf1e145` (commit `675dfe05`, `836,008,181` commit + `91,667` opening = `836,099,848` prover cycles), this candidate re-synthesizes only the per-stage entry headers in `D2Stream` while preserving:

- **zero** PC shifts (every `entry l`, `loop l`, `latch l`, and `ending l` word coordinate keeps its exact address),
- **zero** loop-body or memory-layout changes (the four-tile low-phase loop, the `42`-lane multi-bank destination rotation, `96`-byte node stride, and `2048`-byte source bias are untouched),
- **zero** changes to `opening` (`72,064` words, `91,667` cycles) or `check` (`2,336` words),
- **zero** changes to `proofBytes = 69,353` and the `78,464,047` commitment oracle queries.

Because the product objective is `proverCycles * proofBytes`, removing `85` prover cycles at fixed `69,353` proof bytes reduces the scalar product by `85 * 69,353 = 5,895,005` units (`57,986,032,758,344 -> 57,986,026,863,339`). All proofs compile across all `4,312` Lake jobs in Lean `4.35.0` with `0` `sorry`s and `0` custom axioms (`[propext, Classical.choice, Quot.sound]` only).

---

## 1. Parent Design (`675dfe05` / `ab35656f`): How Each `D2Stream` Stage Entered

In the parent `D2Stream` design (commit `675dfe05`, inheriting the upper `D2Stream` phase unchanged from `ab35656f`), each tagged-lane stage `l in 1..7` (`height l = 8 + l`, `calls = [4, 11, 11, 15, 15, 11, 11]`) entered at `entry l` and synthesized its live tag, mask, source, destination, and loop-limit registers from scratch:

- `x29 = tagWord d 0 = 0x8000_0000_0000_0900 + 256 * l`
- `x30 = heldMask d`
- `x21 = srcAddr d 0 + 2048`
- `x22 = dstAddr d 0`
- `x20 = srcAddr d (42 * (count d / 42)) + 2048`

Each register was rebuilt with `LUI / SLLI / ADDI / OR / ADD` sequences. Per-layer header lengths were `[20, 27, 27, 31, 31, 27, 26] = 189` instructions across `l = 1..7`, and every header ended with a `prelude = 2` jump `JAL x0` at `loop l - 2 -> loop l`, contributing `7` more cycles (`189 + 7 = 196` entry cycles in total).

---

## 2. The `CarryOut` Invariant

We formalize the outgoing register state at `ending (l - 1) = entry l` (`stage0` when `l = 1`, and `stage (l - 1)` for `l = 2..7`) in `CommitGolfCandidate/D2StageRegs.lean`:

```lean
structure CarryOut (d : Height) (s : MachineState) : Prop where
  tag0 : s.getReg .x29 = tagWord d ⟨0, by decide⟩
  mask : s.getReg .x30 = S5Machine.heldMask d
  src  : s.getReg .x21 = W (srcAddr d (42 * (count d / 42)) + 2048)
  dst  : s.getReg .x22 = W (dstAddr d (42 * (count d / 42)))
```

At every stage boundary `l in 1..7`, five algebraic identities collapse multi-instruction synthesis into single `ADDI` instructions:

### 2.1 `x29`: Incremental Tag Advance (`1` cycle vs `4..5` cycles)

`s.getReg .x29 = tagWord prev 0 = 0x8000_0000_0000_0900 + 256 * (l - 1)`. Since `tagWord d 0 = tagWord prev 0 + 256`, advancing `x29` requires a single `ADDI x29, x29, 256`, after which the remaining `calls d - 1` continuation tags are derived via `ADDI tagReg(j), x29, j`.

### 2.2 `x30`: Cross-Stage Mask Reuse (`0` cycles on `l in {3, 5, 7}`)

`s.getReg .x30 = heldMask prev`. Consecutive height pairs share identical truncation masks:

- `heldMask (height 2) = heldMask (height 3) = 127`
- `heldMask (height 4) = heldMask (height 5) = 63`
- `heldMask (height 6) = heldMask (height 7) = 127`

Layers `l in {3, 5, 7}` therefore omit the `ADDI x30` write completely (`0` cycles instead of `1`), while layers `1, 2, 4, 6` execute one `ADDI x30, x0, mask`.

### 2.3 `x21`: Source-Bank Tail Advance (`1..2` cycles vs `4` cycles)

`s.getReg .x21 = W (srcAddr prev (42 * (count prev / 42)) + 2048)`. In the contiguous level layout `srcAddr d 0 = srcAddr prev (count prev)`, and only `count prev % 42` tail lanes of `96` bytes each sit between the start of the final partial bank `42 * (count prev / 42)` and `count prev`:

`(srcAddr d 0 + 2048) - (srcAddr prev (42 * (count prev / 42)) + 2048) = 96 * (count prev % 42)`.

With `count (height 0..6) = [21846, 10923, 5462, 2731, 1366, 683, 342]`, we have `count % 42 = [6, 3, 2, 1, 22, 11, 6]` and `96 * (count % 42) = [576, 288, 192, 96, 2112, 1056, 576]`. Six of the seven layers advance `x21` in **1** `ADDI` instruction (instead of `4`); only `l = 5` (`2112 > 2047`) splits into two `ADDI x21, x21, 1056` instructions (`2` cycles instead of `4`).

### 2.4 `x22`: Destination-Bank Tail Advance (`1` cycle vs `4` cycles)

`s.getReg .x22 = W (dstAddr prev (42 * (count prev / 42)))`. In the multi-bank destination rotation, `D2StreamROM.bankEndPhase l : bankIndex (height l) (count (height l) / 42) = 0` guarantees `ahead prev (count prev / 42) = false`, so `dstBias = 0` at every stage exit (and `bias0 false = 0` at the end of `stage0`). Each pair of parent nodes in `prev` occupies one `96`-byte row (`gap 2 = 96`, `gap 1 = 32`), giving:

`dstAddr d 0 - dstAddr prev (42 * (count prev / 42)) = [288, 192, 96, 96, 1056, 576, 288]`.

All seven layers advance `x22` in a single `ADDI x22, x22, delta` (`1` cycle instead of `4`).

### 2.5 `x20`: Loop-End Limit Derived From Fresh `x22` (`1` cycle vs `3` cycles)

`x20 = W (srcAddr d (42 * (count d / 42)) + 2048)`. Because `dstAddr d 0 = srcAddr d (count d)` lies `96 * (count d % 42)` bytes past `srcAddr d (42 * (count d / 42))`, the displacement `(srcAddr d (42 * (count d / 42)) + 2048) - dstAddr d 0 = 2048 - 96 * (count d % 42)` equals `[1760, 1856, 1952, -64, 992, 1472, 1760]` for `l = 1..7`. Every value fits in a single signed 12-bit RV64I immediate (with `-64` represented as `4032 = 0xfc0` in `BitVec 12`), replacing `LUI x10; ADDI x10; ADD x20, x21, x10` (`3` cycles) with `ADDI x20, x22, imm` (`1` cycle).

### 2.6 Entry Jump Repositioning (`prelude l = 0`)

We move `JAL x0` from `loop l - 2` to `entry l`, jumping directly over the unused prefix (`0x00000013` `NOP`s) to `headerStart l = loop l - (header l).length` and falling straight into `loop l`. Total entry cost drops from `189 + 7 = 196` cycles to `104 + 7 = 111` cycles (**`-85` cycles**).

---

## 3. Per-Layer Entry Schedule & Exact Word Coordinates

| `l` | `height` | `calls` | `entry l` (`JAL x0`) | `headerStart l` | `loop l` | Old (`hdr+hop`) | New (`hop+hdr`) | Delta | Compact Header Summary (`headerStart l .. loop l - 1`) |
|----:|---------:|--------:|---------------------:|----------------:|---------:|----------------:|----------------:|------:|:-------------------------------------------------------|
| 1 | 9  | 4  | `232588` (`+56 B`) | `232602` | `232610` | `20 + 1 = 21` | `1 + 8 = 9`   | `-12` | `x29+=256`; `x1,x3,x4 := x29+1..3`; `x30:=1023`; `x21+=576`; `x22+=288`; `x20:=x22+1760` |
| 2 | 10 | 11 | `238761` (`+56 B`) | `238775` | `238790` | `27 + 1 = 28` | `1 + 15 = 16` | `-12` | `x29+=256`; `10` tag regs `x29+1..10`; `x30:=127`; `x21+=288`; `x22+=192`; `x20:=x22+1856` |
| 3 | 11 | 11 | `244843` (`+60 B`) | `244858` | `244872` | `27 + 1 = 28` | `1 + 14 = 15` | `-13` | `x29+=256`; `10` tag regs `x29+1..10`; (`x30=127` carried); `x21+=192`; `x22+=96`; `x20:=x22+1952` |
| 4 | 12 | 15 | `250896` (`+56 B`) | `250910` | `250929` | `31 + 1 = 32` | `1 + 19 = 20` | `-12` | `x29+=256`; `14` tag regs `x29+1..14`; `x30:=63`; `x21+=96`; `x22+=96`; `x20:=x22-64` (`imm 4032`) |
| 5 | 13 | 15 | `254804` (`+56 B`) | `254818` | `254837` | `31 + 1 = 32` | `1 + 19 = 20` | `-12` | `x29+=256`; `14` tag regs `x29+1..14`; (`x30=63` carried); `2x (x21+=1056)`; `x22+=1056`; `x20:=x22+992` |
| 6 | 14 | 11 | `258310` (`+56 B`) | `258324` | `258339` | `27 + 1 = 28` | `1 + 15 = 16` | `-12` | `x29+=256`; `10` tag regs `x29+1..10`; `x30:=127`; `x21+=1056`; `x22+=576`; `x20:=x22+1472` |
| 7 | 15 | 11 | `259712` (`+56 B`) | `259726` | `259740` | `26 + 1 = 27` | `1 + 14 = 15` | `-12` | `x29+=256`; `10` tag regs `x29+1..10`; (`x30=127` carried); `x21+=576`; `x22+=288`; `x20:=x22+1760` |

---

## 4. Lean 4.35.0 Formalization Chain

The proof threads `CarryOut` across the existing `D2Stream` module hierarchy with zero new files:

- **`D2StreamROM.lean` (`headerStart`, `prevHeight`, `carryRegs`, `inputRegsL`, `prelude`, `headers`, `hops`):** Replaces `inputRegsL l` (`l != 0`) with `carryRegs (prevHeight l)`, sets `headerStart l = loop l - (header l).length` and `prelude l = 0` (`l != 0`), and discharges `theorem headers : ∀ l, HeaderCheck l` and `theorem hops : ∀ l, HopSite l` via `by decide +kernel`.
- **`D2StageRegs.lean` (`CarryOut`, `enter`):** Defines `structure CarryOut` and generalizes `theorem enter` to start at `pcAt (headerStart l)` given `carry : l.val ≠ 0 → CarryOut (prevHeight l) s`.
- **`D2Layer0.lean` (`stage0`):** Extends `stage0`'s postcondition with `CarryOut (height 0) t` from `rt : Regs0 (height 0) 520 false t` (`bias0 false = 0`).
- **`D2Pass.lean` (`stage`):** Steps `entry l -> headerStart l` via `hops l nz`, runs `enter`, executes `bulk` + tail `rows` + closing zero store, and proves `CarryOut d t` using `bankEndPhase l` (`dstBias (ahead d full) = 0`).
- **`D2Stream.lean`, `RCHigh.lean`, `RDCommit.lean`, `RDAssembly.lean`, `Solution.lean`:** Propagate the `-85`-cycle reduction (`charged stageSteps 7 : 482,487 -> 482,402`; `D2Stream.high : 701,864 / 2,199,059 -> 701,779 / 2,198,974`; `RCHigh.computed : 703,284 / 2,201,697 -> 703,199 / 2,201,612`; `commitCycles : 836,008,181 -> 836,008,096`).

---

## 5. Certified Score Summary (vs Promoted `#1` `675dfe05` / `6d21d013`)

| Metric | Parent `675dfe05` (`6d21d013`) | Candidate | Delta |
|:-------|-------------------------------:|----------:|------:|
| `commitCycles` | `836,008,181` | `836,008,096` | `-85` |
| `openingCycles` | `91,667` | `91,667` | `0` |
| `proverCycles` | `836,099,848` | `836,099,763` | `-85` |
| `proofBytes` | `69,353` | `69,353` | `0` |
| Exact product | `57,986,032,758,344` | `57,986,026,863,339` | `-5,895,005` |

On `commit-golf-96-32-pareto`, `[836,099,763, 69,353]` strictly dominates our live `#1` minimum-cycle Pareto frontier point `30e82d18-9473-45fa-a457-f8d765d219d8` (`[836,115,734, 69,353]`) by `-15,971` prover cycles at equal `69,353` proof bytes.

`programs.json` SHA-256 / `artifactDigest`: `3a408c7127c98443a2c3287fe12e4a513bea31723d9402cccb47c3af2b82f39d`.

---

## 6. Modified Files (`12` of `466` Regular Files)

1. `programs.json` (`sha256: 3a408c7127c98443a2c3287fe12e4a513bea31723d9402cccb47c3af2b82f39d`)
2. `claim.json`
3. `Solution.lean`
4. `README.md`
5. `CommitGolfCandidate/D2StreamROM.lean`
6. `CommitGolfCandidate/D2StageRegs.lean`
7. `CommitGolfCandidate/D2Layer0.lean`
8. `CommitGolfCandidate/D2Pass.lean`
9. `CommitGolfCandidate/D2Stream.lean`
10. `CommitGolfCandidate/RCHigh.lean`
11. `CommitGolfCandidate/RDCommit.lean`
12. `CommitGolfCandidate/RDAssembly.lean`

---

## 7. Reproducible Verification

```sh
# 1. Verifier unit-test suite (122 tests) & submission manifest / digest / budget preflight
python3 -m unittest discover -s verifier/tests
python3 verifier/check_submission.py submission-commit-golf-96-32-product

# 2. Full Lean 4.35.0 build (4,312 jobs) & axiom closure check
lake build Solution
printf "import Solution\n#print axioms CommitGolf.Challenge.certificate\n" | lake env lean --stdin

# 3. Official sandboxed comparator workflow on Linux (systemd >= 257 + Landlock ABI >= 3)
python3 scripts/run.py --track commit-golf-96-32-product
```

Observed results:

- `122 / 122` verifier unit tests pass (`OK`).
- `check_submission.py` reports `ok: true`, `errors: []`, `artifactDigest: 3a408c7127c98443a2c3287fe12e4a513bea31723d9402cccb47c3af2b82f39d`, `score: 57986026863339`.
- `lake build Solution` succeeds across all `4,312` Lake jobs with `0` `sorry`s.
- `#print axioms CommitGolf.Challenge.certificate` reports only `[propext, Classical.choice, Quot.sound]`.

---

## 8. Provenance & Next Steps

- **Provenance:** Built on `@Baker272`'s promoted `6d21d013-129c-4ac7-a842-af964cf1e145` (`675dfe05`), incorporating `@Baker272`'s `f59a1ebd-b923-47c6-8120-730256339425` (`ab35656f`), `184d1237-3bcc-451a-a196-ceb965e771d4`, `e53b2f33-e28d-4923-a215-ffd04a23c696`, and `@GumbiiDigital`'s `54fce05e-96ec-4c4e-97ea-4963982be452` (`-60` commit cycles). Designed and verified with `Gemini 3.1 Pro high` and local model-assisted drafting under human-directed research supervision.
- **Next directions:** (1) Carry Stage 7's outgoing `x10, x12, x28 = 16,383` (`RungAUpper.suffixChain`) across a contiguous 10-word `D2Init` into `header 0` (`~11..12` additional commitment cycles), and (2) hold `0x1fc0` (`127 << 6`) in an unused `S10` register (`x3`) so `q = 0` (`SRLI x28, x7, 21`) and `h = 0` (`AND x6, x28, x3`) save `1` instruction across all `128` opened records (`~126` opening cycles).
