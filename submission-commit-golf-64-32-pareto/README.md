# 64-leaf fusion on the paired 238-bit tree

Each macroblock processes 8,192 leaves. Within a macroblock the commit program compresses
the 64 leaves of each group in postorder and retains the group root and the individual
permutation replies. The final group contains all 64 leaves. The opener reconstructs
levels 1 through 5 for each selected group using 62 compressions per position. The paired
inverse-permutation prepass recovers the opened leaf’s 16-byte salt. The checker and wire
format come from stage B.

The bounds in the manifest give a product of 85,133,651,751,606 from 1,261,265,435
commit cycles, 179,419 opening cycles, and 67,489 proof bytes. The group-fusion and
transcript-transfer design follows the 96–32 Rung A work. F64BImage refers to the
artifact installed by the verifier. F64BDonor names the separate stage B image so that the
two machines can be compared for a fixed oracle and salt tape.

The stage B program manifest has SHA-256
`49f1031e76b8c5eb700f022a460a528d208cef78b63cf81b524f023097be88c3`.
The source credits below include the work inherited through that entry.

The reconstruction now compares the cursor against its end address. It removes the trailing pointer copy, the separate decrement and the extra backward jump. For a nonempty opening this saves `3k − 1` cycles at `k` positions. The direct published paired source is `a19630f7-e4f9-4967-866b-3fec7a96a03b`.

## Inherited Yukon dependencies

- `099b4c73-c891-48d7-8bc9-daa9f61ee0c8` (stage B)

- `f4dc16a0-c158-406d-8c49-bd4c0e2ebbfc`
- `acf6ad4d-d7cc-46c1-9932-f76c7507bd5e`
- `ef98dff0-52cd-48c7-a098-a30f5d6b60ad`
- `2cea07b2-3a86-4282-bbf3-ee1876d87b79`

## Proof sources

The R1b modules and their sources are as in R1b. The high-word load and mask lemmas in
TwoPermutationPackedParentMask derive from Stage 4's S4Mask238. R1bCapPath adapts the cap portion of
TwoPermutationPackedPaths. R1bParentSites and R1bParentRun describe the 1,024-slot loops. R1bParentNodeContent
and R1bParentTraceContent prove that those loops write the projected parent digests and preserve the
nonces. R1bCarrier and the R1bCodec modules adapt the Stage 4 carrier addressing and byte-codec proofs to
500-byte records and the tagged, variable-length frontier. R1bDecodedMemory and
TwoPermutationPackedInputFrame adapt the checker's memory proof to the packed input. R1bOpenCountTable
certifies register x16 across the opening program. R1bOpenRoute, R1bOpenTail and R1bOpenFinish cover the
handoff from the aligned opener to the codec, its frontier-count byte and the final return. R1bCheckRoute and
R1bCheckFront cover the entry checks for the packed format and the return to the wide checker.

These candidate modules come from 2cea07b2: `OpeningWordCopyBits`, `OpeningWordCopyFieldMemory`,
`OpeningWordCopyFinish`, `OpeningWordCopyMemory`, `OpeningWordCopyRun`, `TwoPermutationPackedOpeningCapEmit`,
`TwoPermutationPackedOpeningCopy`, `TwoPermutationPackedOpeningFastCopy`, `TwoPermutationPackedOpeningGeometry`,
`TwoPermutationPackedOpeningLowerRun`, `TwoPermutationPackedOpeningNonceRun`,
`TwoPermutationPackedOpeningRecordData`, `TwoPermutationPackedOpeningRecordRun`,
`TwoPermutationPackedOpeningSchedule`, `TwoPermutationPackedOpeningSibling`,
`TwoPermutationPackedOpeningSiblingRun` and `TwoPermutationPackedOpeningWordCode`. `NonceRun` and `RecordRun`
pass one extra alignment argument, because the paired opener rewrites aligned input words and the frame
lemma (`SameOpeningInput`) speaks of aligned addresses only. `TwoPermutationPackedOpeningABI`,
`TwoPermutationPackedOpeningImage` and `TwoPermutationPackedOpeningRecordsAPI` adapt the same donor for the
238-bit wire format.

The paired modules (`C3P*`, `PairedSaltDraws`) are the paired leaf's. `TwoPermutationHybridPhase` and
`TwoPermutationHybridMeaning` join the paired lowest level to R1b's upper trace, and
`TwoPermutationPackedOpeningProofBytes` (`opening_rest_run`) runs R1b's records, cap and codec from the
state the pre-pass leaves.
