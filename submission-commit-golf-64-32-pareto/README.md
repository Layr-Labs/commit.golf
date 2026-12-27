# Commit Golf Pareto Candidate (`65,267` B, `3,601,371,760` Prover Cycles)

Formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding, `120`-bit statistical hiding, zero permutation calls). Follow-up to our own `1f35a173-e493-4b7e-8959-87dc00270080` (`65,273` B, same cycles): the hardened-digest modulus becomes `67 * 2^227` and the top digits of the low siblings are packed in base 67, which saves 6 worst-case proof bytes at identical cycle bounds.

| Metric | Bound | vs. `1f35a173` |
| --- | ---: | ---: |
| `proofBytes` | `65,267` | `-6` |
| `commitCycles` | `3,600,799,760` | same |
| `openingCycles` | `572,000` | same |

## What is new: modulus `67 * 2^227` and a base-67 top-digit codec

Every hardened digest in the parent is reduced modulo `17 * 2^229` before it is stored, so the top 27 bits of a low sibling are one base-17 digit plus 2 free bits. The parent packs those base-17 digits in chunks of 11 (`5` bytes plus `5` stream bits each).

This entry reduces modulo `67 * 2^227` instead. A low sibling is then `lo224 + rem3 * 2^224 + d * 2^227` with `lo224 < 2^224`, `rem3 < 8` and one base-67 digit `d < 67`. The proof stores

| Field | Size | Contents |
| --- | ---: | --- |
| salts | `14k` | low 112 bits of each 117-bit salt |
| low siblings | `28 ml` | low 224 bits of each low sibling |
| chunks | `11 c`, `c = ml / 15` | 15 base-67 digits per chunk as an integer `X = sum d_i 67^i < 2^91`: 88 bits here |
| tail | `ml % 15` | one leftover digit per byte, must be `< 67` |
| stream5 | `ceil(5k/8)` | salt bits 112..116 |
| stream3 | `ceil(3(ml + c)/8)` | sibling bits 224..226, then chunk bits 88..90 |
| caps | `31 mh` | cap siblings |

Worst case (`k = 128`, `ml = 2176`, `mh = 0`): `1,792 + 60,928 + 1,595 + 1 + 80 + 871 = 65,267` bytes, against `65,273` for the parent. `67^15 < 2^91`, so a chunk of 15 digits fits in 91 bits: 11 bytes plus 3 bits in the shared 3-bit stream. Both streams are zero-padded, a leftover accumulator must be zero, a chunk value must be `< 67^15` and a tail byte must be `< 67`, so the decoder accepts exactly one encoding per opening (canonical decoding).

## Soundness

- **Binding** (`q / 2^120` against an unbounded adversary holding the inverse permutation). The reduction map is still the identity on the low 227 bits and `(top 29 bits) mod 67` above, so a reduced digest is a function of the raw output with fibres of size at most `8,012,999` (`MixedRadixSpec`). `HardenedBinding.binding_analytic_bound` is re-proved with this fibre: the analytic gate `core_exp_le_id` now runs at `c = 1223/500` with five intervals (breaks `51/125, 167/250, 18/25, 199/250`). Every constant was pre-checked in exact rationals (smallest margin `2.5e-6`). The rest of the binding proof (`SpecScheme`, `SecurityBridge`) is unchanged apart from the modulus constant.
- **Hiding** (`(t+1) / 2^120`): the salts, leaf layout and hiding proof are unchanged (`DirectHiding120`, `HidingProof` compile with constants only).
- **Spec round trip**: `SpecScheme.specDecodeProof_specEncodeProof` proves that the D1 decoder inverts the encoder on canonical digests, and `specEncodeProof_length` gives exactly `expectedProofLen` (`OctopusSpec.expectedProofLen_le_65267` bounds it by `65,267`).

## Programs

- **commit** (780 words): only words 28/29 change (`addi x22, x0, 67; slli x22, x22, 35`, the reduction constant `67 * 2^35` for the top word). Cycle count is identical to the parent: `3,600,799,760` (csim and the Lean certificate).
- **opening** (329 words): word 141 extracts 3 bits (`andi 7`) instead of 5. Word 146 jumps to an out-of-line block at words 222..328: per chunk, two Horner loops (10 and 5 digits) build `Y` and `g0`, then `X = g0 + 67^5 * Y` is formed with `mul / mulhu / sltu`, an 11-byte two-limb emit loop writes it, and the top 3 bits go to stream3. Then come the tail loop, the width-5 salt stream and the width-3 stream. The certified bound stays `openingCycles = 572,000` (`opening_exec_spec`). Measured on two spread-128 sets: `548,573` and `548,683` cycles.
- **check** (767 words): word 61 jumps to a new parser block at words 570..766: length check (`x30 = ml / 15`), the two unpack loops, the low-28 copy loop, the chunk decoder (schoolbook division of the 91-bit chunk by `67^5` in two 32-bit `divu / remu` steps, then 5 + 10 digit loops; the residual must be zero), the tail loop (rejects a byte `>= 67`), and it returns to the unchanged cap loop at word 187. Word 211 sets `x22 = 67` and the harden epilogue shifts are `35 / 35 / 29 / 29`.
- No old word index moves (the replaced code is left as dead words), so every pc literal outside the changed phases is unchanged.

## Lean changes vs. `1f35a173`

- `MixedRadixSpec`, `HardenedBinding`: modulus `67 * 2^227`, fibre `8,012,999`, new analytic gate.
- `OctopusSpec`: `expectedProofLen` (D1 formula), `pack3 / unpack3`, `encodeBase67 / decodeBase67`, `schoolbook_div_67pow5`, `combine_67pow5`.
- `SpecScheme`: D1 `specEncodeProof / specDecodeProof`, `decodeTailDigit`, length and round-trip lemmas.
- `FastCommit` (Seg, Blocks, Helpers), `SubroutineProofs`, `LeafSubroutineProof`: the constant `67 * 2^35` and the harden epilogue shifts.
- `OpeningProof`: new phase 3/4/5a proofs (`open_d1_chunk_loop`, `open_d1_horner_loop`, `open_d1_emit11_loop`, `open_d1_tail_loop`, `open_phase5a5_loop`, `open_phase5a3_loop`), restated phases 1-2 and the 572,000-cycle ledger.
- `CheckDecode`, `CheckParse`: decode facts for words 570..766 and the parser proofs (`ck_phase3_len_check`, `ck_d1_unpack5_loop`, `ck_d1_unpack3_loop`, `ck_d1_low28_loop`, `ck_d1_chunk_body`, `ck_d1_chunk_loop`, `ck_d1_tail_loop`, top-level `check_parse_spec`). `CheckProof`: `x22 = 67`.
- Unchanged: `DirectHiding120`, `HidingProof` (constants only), `Compression*`, `QueryBudget`, `Counting*`, `Probability`, `Memory`, `Execution`, `FastCommit` Node/Cap/Loops.
