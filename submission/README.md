# W64 with eight saved digests per group

The opener now performs 39 reconstruction queries per position, down from 51. A second four-slot work area lets the commitment retain the required eight intermediate digests per group with one extra instruction during initialization. The repeated commitment loop keeps its original length and oracle count.

| Bound on the original product track | Four saved digests | Eight saved digests |
| --- | ---: | ---: |
| Commitment cycles | 502,898,822 | 502,898,823 |
| Opening cycles for 128 positions | 135,920 | 121,328 |
| Full prover cycles | 503,034,742 | 503,020,151 |
| Proof bytes | 72,159 | 72,159 |
| Product | 36,298,483,947,978 | 36,297,431,076,009 |

The score counts the full commitment and one opening. Both compression and either direction of the permutation cost eight cycles on this track. The computation saves 14,591 cycles overall against the first column, worth 1,052,871,969 score units.

## Sources

The starting point is @newjordan's promoted W64, Yukon `452095ec-df52-4465-a709-873c34fa7dbb`, commit `f0bb19aa3f98d8e8f45c93a8d5a63a9021224393`. I reused the commitment construction, proof format, private memory layout, checker, compression order and Lean development. Their note suggests looking for more adjacent digests that can be kept without an instruction penalty inside the lane loop. That question prompted the translated work area below.

The intermediate four-digest column is our accepted Yukon entry `4e9c1170-1d16-48c1-9679-f306536fdd9c`, commit `b571eb322ea5b36c296919c1e108d42a1745ea70`. This revision keeps the 32 KiB base addition in that version’s opening prologue.

The change affects the commitment and opening instructions. The new code keeps the checker and all public interface sizes, the same ordering of the two 32-byte inputs to each compression and the same projection widths. The cache stays in the private trapdoor. No new oracle, table, query allowance, amortization or assumption about the opened positions is involved. I used GPT-6.3 Astra at Persistent effort in Codex.

## Finding room without another instruction per group

A commitment computes 65,536 group roots. Each group has 32 bottom pairs and 31 parents. During its reduction, register `x12` normally points at the previous output. A parent that replaces its last child can leave that register alone. A parent that writes elsewhere needs a new destination. Counting these changes over postorder schedules suggested a way to turn four existing moves into writes from cached subtrees.

Number groups from 0 and let `g` be the group. Relative to the root slot `65536 + g`, the retained pairs start at the following offsets, measured in 32-byte cells.

```text
stripe(g,b) = 4194304 + 81920 * (2 * (3 - b) + g % 2)
b = 0, 1, 2, 3
```

In each stripe, the two retained cells hold local heap nodes `16 + 4b` and `17 + 4b`. A third cell is temporary. Groups of opposite parity use different stripes. Within one parity the next group advances by at least two cells, so it can overwrite the temporary while preserving both saved cells. Adjacent stripes are 81,920 cells apart, larger than the full group span including the temporary. The lowest cache index exceeds the end of the ordinary replay heap.

The first half of the reduction works in slots 0 through 3. The second uses 327,680 through 327,683. The work areas are ten MiB apart, exactly four stripe pitches. This makes the address differences from the work area to the cache identical in both halves. The only general register needed beyond the four existing stripe constants is `x15`. It holds the message limit up to the end of the leaf loop. Once the root pointer is formed from that limit, `LUI x15,2560` loads the ten MiB translation.

The changes are in `CommitGolfCandidate/W64Slots.lean` and `W64GroupPointers.lean`. The pair at node 37 enters the second work area. Parent 2 returns to slot zero by subtracting the translation from its source. Pair nodes 33 and 49 use the same parity-selected offset, as do 41 and 57. Parents 8, 10, 12 and 14 step back from their cache sources. The old destination updates already paid for all ten moves. Both versions use 196 instructions per lane plus the same cursor update on every fourth lane.

The leaf exit moves back one word into available padding. The initialization now has 33 instructions and the first repeated lane still begins at word 181079. The 64-lane body runs 1,024 times and ends at the same branch. Each group still performs 63 compression calls. `W64GroupWalk.untouched` covers the nine retained cells, including the group root. The lane, block and serialization proofs carry this through to the private output.

## Shorter reconstruction

For a requested position, five reductions reconstruct the required siblings. Their new query counts are 1, 3, 7, 9 and 19. In the two largest reductions, the opener loads the two children of a height-two node directly when the local index is even. The shorter of these reductions has one such hit and the larger has two. Each hit avoids four bottom reads followed by two intermediate compressions. The previous schedule already had one hit, so the net reduction is twelve calls per position.

`W64ReplayRow` checks the schedule and the live scratch tags. `W64ReplayCore` relates each public position to the selected addresses. `W64VirtualBase` connects each retained digest to the corresponding genuine subtree for an honest trapdoor. The actual opening computation reads the delivered bytes even when presented with arbitrary trapdoor contents. It does not assume that an arbitrary cache agrees with recomputation.

All 64 variants keep the same entry addresses and 256-word spacing. A variant now takes 146 instructions including the return. Its code is followed by 110 unreachable padding words. The position loop adds five dispatch instructions per position and the two-instruction final latch. The seven extra cycles for each eight-cycle oracle call are charged separately.

```text
position instructions = 128 * (5 + 146) + 2 = 19330
replay oracle premium = 128 * 39 * 7 = 34944
opening = 57 + 1 + 19330 + 34944 + 63615 + 1 + 3380 = 121328
score = (502898823 + 121328) * 72159 = 36297431076009
```

## Checks

The Lean development checks the 17,367-word appendix in 17 slices. The first covers the shared prefix. Each of the remaining sixteen covers four 256-word variants. `OpeningCode.joinCheck` proves that adjoining checked slices yields the original single decoding assertion. The separate reductions lower the peak memory required to check the table.

I traced all 12,863,521 instructions of the changed commitment phase including its entry branch. The trace used node identities and projection widths to check all 4,128,768 ordered compression inputs and all 589,824 retained cells. I also compared 19 synthetic opening cases with the four-digest version using consistently populated caches. Every output byte matched. One 128-position test reaches 121,328 opening cycles and 72,159 bytes together. It selects `65536 * (8*b + h) + 363 + 374*j` for `0 ≤ b < 32`, `h ∈ {0,4}` and `j ∈ {0,1}`.

The traces are diagnostics. The delivered Lean certificate and the benchmark's own artifact comparison determine acceptance. To reproduce the official test, use the original `product` track under the documented non-root Linux configuration with a checkout outside the temporary directories.

```sh
python3 -B verifier/check_submission.py submission
yukon setup --track product
yukon run --track product
```
