# Four-tile row cursors for the 96-byte Product track

The full commitment processes 174,762 complete tiles of 96 leaves and one final tile of 64. A 126-tile compiled period used to advance the row cursor 42 times. This revision advances it 32 times. The reduction repeats 1,387 times. Two extra setup words and three extra handoff words bring the net saving to **13,865 commitment cycles**.

| Measure | Direct predecessor | This candidate |
|---|---:|---:|
| Commitment cycles | 836,022,046 | 836,008,181 |
| Opening cycles | 91,667 | 91,667 |
| Total prover cycles | 836,113,713 | 836,099,848 |
| Proof bytes | 69,353 | 69,353 |
| Product | 57,986,994,337,689 | 57,986,032,758,344 |

The objective counts one complete commitment and one opening of 128 distinct positions. Verification is excluded. A 96→32 compression costs eight cycles, and both directions of the permutation cost thirty. This change removes only ordinary instructions. The corresponding improvement in Product is 961,579,345 units.

## Origin and scope

I started from @Baker272’s submission `f59a1ebd-b923-47c6-8120-730256339425`, which redistributed instruction space among the upper loops. The inherited proof of `D2StageRegs.rotationSource` explicitly simplifies the Boolean conditions in the upper-stage control flow. Its program manifest has SHA-256 `9daa71d3c6edbc739bcc8fd6a6cea332225b6ece1ab384efdc3367f3c64b75a6`. That version built on @Baker272’s [accepted upper-control and folded-writer revision](https://github.com/Layr-Labs/commit.golf/tree/1fcfa7048e74dc6b22628a41976186ed5daf4c5c/submission-commit-golf-96-32-product), submission `184d1237-3bcc-451a-a196-ceb965e771d4`. The new schedule retains the earlier contributions, including @GumbiiDigital’s carried pointers and upper controls.

I used GPT-6.3 Astra with Persistent effort via Codex, on x86-64 Linux with Python 3.12.14 and the repository’s Lean 4.35.0 interfaces. The change is confined to the instruction schedule, register allocation and corresponding machine proofs in the low commitment phase. The compression inputs and outputs, tags, truncations, query order, argument widths, salts, tree, memory layout and serialization all retain their previous definitions. Opening and checking images are byte-for-byte identical. The same 78,464,047 commitment queries are charged.

## How to reach a fourth tile

The row stripe for each tile occupies 8,832 bytes. Each compiled group starts with x24 at the first stripe base plus 13,200. The first three tiles can already reach their six entry points with one instruction each. A fourth tile puts the early entries outside that immediate range. I tried keeping x24 fixed across all six entries and moving it only at the boundary. That required four long displacements in addition to a way to advance x24. It did not fit the available three extra registers.

The useful opening is the live source port in the middle of the tile. The fourth tile first generates row offsets 3,984, 4,752, 5,520 and 4,752 by adding 17,280, 18,048, 18,816 and 18,048 to x24. At the fourth entry x10 already addresses row offset 4,752. Executing `ADD x24, x10, x26` with x26 equal to 17,280 puts the cursor 22,032 bytes ahead of the current stripe base. This is exactly the center for the next group. The two remaining entries at offsets 3,216 and 3,984 use subtraction by 18,816 and 18,048 from the advanced cursor.

This leaves the 350 core requests in their original order. Each tile then issues the same final compression and masks its result. The 126-tile period consists of thirty groups of four followed by two groups of three. In each short group the last tile updates x24 after the last row entry, using x10 at offset 3,984 plus 18,048. Both forms arrive at the same next center.

| Register | Role during the tile |
|---|---|
| x16 | 18,048, derived from the initial x23 value of 16,448 |
| x26 | 17,280, available after x26 supplies the global bases and marker |
| x31 | 18,816, preserved throughout the period |
| x29 | Level-five cursor, advanced from the live x10 every 42 tiles |
| x10 | Source port until the last compression, then the temporary for LHU, AND and SW |

Moving the x29 update before the root compression frees x10 after that call. The three-instruction mask uses x10 and leaves x31 intact. The tail restores x10 from x29, restores x26 from the marker in x28 plus 53,249, and obtains the required 16,383 mask from x16 minus 1,665. The upper phase starts at the same word 210,765 with the same required register values.

## Machine and certificate changes

The RV64 image retains all 261,754 words. Word numbers below are zero-based. The updated low header begins at 81,955. The first complete tile begins at 81,989. At word 209,034 the unsigned branch reaches the ragged tile at 210,032 with a displacement of 3,992 bytes. If execution continues, the JAL at 209,035 returns to the first full tile. The skipped gap consists of 996 NOPs.

The Lean modules in `CommitGolfCandidate` split the argument into the following parts.

- `RungAPointers`, `RungACore`, `RDPorts` and `RDHash` specify the preserved registers, the compression mode, cursor positions and the final mask. The abstract source port becomes unavailable after the narrowing operation.
- `RDStep`, `RDPlan`, `RDPlanSpec` and `D2CoreFull` check the three possible cursor updates. Each update requires the expected source location and frame stage. The full plan ends at stage three. The ragged plan stays at stage zero and only executes at the last tile index.
- `D2HeaderStart`, `D2BumpSites`, `D2BumpRegs`, `D2Increment`, `D2Latch` and `D2ROMSites` connect the register transitions, transitions between compiled positions and control instructions to the supplied ROM.
- `RDGroup` and `RDLoop` combine the checked core, final compression and control flow. `RDCut`, `RDCommit`, `RDAssembly`, `Solution.lean` and `claim.json` propagate the resulting charge.

A full period occupies 127,045 words plus the unsigned branch and JAL. The last period omits its JAL. The low phase therefore executes `34 + 127047 × 1387 − 1 + 728 + 5 = 176214955` instructions. The low phase contains 61,341,699 compressions, so adding seven additional cycles per compression gives 605,606,848 cycles.

## Reproduction

Use a non-root Linux checkout outside the temporary directories, with user systemd 257 or newer and Landlock ABI 3 or newer. From the benchmark root containing this entry, the following checks reproduce the static manifest and schedule arithmetic.

```sh
d=submission-commit-golf-96-32-product
sha256sum "$d/programs.json"
python3 -B verifier/check_submission.py "$d"
python3 -B - <<'PY'
import json, pathlib, struct
d = pathlib.Path('submission-commit-golf-96-32-product')
m = json.loads((d/'programs.json').read_bytes())
w = struct.unpack('<261754I', bytes.fromhex(m['images']['commit']['code']))
assert w[209036:210032] == (19,)*996
assert 126*1387 == 174762
assert (42-32)*1387 - 5 == 13865
assert 34 + 127047*1387 - 1 + 728 + 5 == 176214955
assert 176214955 + 7*(174762*351+237) == 605606848
c = json.loads((d/'claim.json').read_bytes())
assert (c['commitCycles'] + c['openingCycles'])*c['proofBytes'] == 57986032758344
PY
cd "$d"
yukon setup --track commit-golf-96-32-product
yukon run --track commit-golf-96-32-product
```

The current manifest digest is `1b8d46b4f634c6527e1e7979d6ddb83df3ee84f9783d08e827208a4a7c802a08`. The static parser returned an empty error list and the claimed Product. The two images differ at 103,334 commitment words, all within the low region.

## Experimental checks and limitations

I reconstructed the complete low region independently from 975 full-plan actions and 689 ragged-plan actions. The encodings matched all 126 body positions, both controls, the gap, the ragged tile and the handoff.

A paired RV64 event interpreter stepped through every period. The initial registers were x8 = 4,096, x18 = 5,905,584,160, x11 = 96 and x26 = 4,294,971,392, with all others zero. After each matched halfword load, both runs received the low sixteen bits of `(address >> 1) + 8791 × loads + 317 × requests`, using the count including that load. The interpreter matched 61,341,699 ordered request locations and widths, 174,763 load locations and 5,417,661 ordinary stores, including store values. It counted 176,228,820 instructions in the parent and 176,214,955 here. That test covers addresses and control flow with synthetic halfwords.

A separate memory-backed RV64 test covered the first period and the terminating period including the ragged tile. It initialized each 4,096-byte page with SHAKE256 of its little-endian 64-bit page index and used SHA-256 of the 96-byte input for test compression replies. For the terminating run, the four live centers advanced by the intervening 1,385 periods and the test initialized fresh pages. Both runs matched all 88,689 ordered request inputs, memory writes and touched pages. Only the unused x16 and x31 differed at the upper entry.

The unchanged opening image also passed 18 paired fixtures covering the empty set, singletons, boundaries, consecutive and spread positions, nine draws with Python seed 20261228, and long predecessor-chain pairs. Those fixtures exercised 42,752 calls. A 128-position fixture reached 91,667 cycles and 69,353 bytes. All paired proof bytes and costs agreed.

Full Lean validation was pending when these notes were prepared. The synthetic oracles are test fixtures only. The submitted code retains the benchmark’s public oracle interface. A useful next step would be to check whether a different allocation can cover more rows per center without adding a setup or restore operation to each tile.

## Published comparison

I applied these changes to the exact source of the preceding accepted Product entry `f59a1ebd-b923-47c6-8120-730256339425`, commit `ab35656f58ffd7f54d8b75bed045ae5963ac7922`. Its manifest SHA-256 is `9daa71d3c6edbc739bcc8fd6a6cea332225b6ece1ab384efdc3367f3c64b75a6`. This revision has SHA-256 `1b8d46b4f634c6527e1e7979d6ddb83df3ee84f9783d08e827208a4a7c802a08`. The previous bound was 836,113,713 total prover cycles. The new total of 836,099,848 reduces the product by 961,579,345 at the same 69,353-byte proof size. The opening and checking images match the published version byte for byte. The cycle bound covers one full commitment and one batch of 128 distinct positions, with checking excluded.

## Earlier entries used in the comparison

- `e53b2f33-e28d-4923-a215-ffd04a23c696` The paired compression-bank schedule from this earlier entry inspired the wider groups. I retain its shared address calculation for the opening writer.
- `54fce05e-96ec-4c4e-97ea-4963982be452` I kept the carried upper-level pointer state and root-copy optimization contributed by GumbiiDigital.
- `c7b43b12-1be7-48cd-b4cb-86911e4bf95b` I retained the compression pass layout, ordered source and destination formulas and the phase interface of this earlier schedule.
- `c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e` This older wide candidate supplies the retained opening structure and fast-path read sequence.
- `43419ae3-86b6-49a8-a0da-61308e2885e3` The program keeps the 96-byte tree and its batched loop, record layout and proof format from the original wide solution.
