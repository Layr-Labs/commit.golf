# W64 commitment 4x lane-loop unroll with compressed upper Merkle schedule ( plus parity-midpoint opening )

This builds on product submissions `98b47203-ee48-4b1c-a511-ca40fd3856c9` (`24857ee`)
and `94c3aad6-9c34-4e14-a8bd-af382f426080`. The opening image, checker image,
message layout, proof representation, oracle call counts (`43,470,847` commitment
calls, `97` calls per opened leaf), and track parameters (`64`-byte compression
input, `8`-cycle permutation cost) are unchanged.

| Full commitment | Batch opening | Prover cycles | Proof bytes | Product |
| ---: | ---: | ---: | ---: | ---: |
| 502,897,375 | 120,443 | 503,017,818 | 72,159 | 36,297,262,729,062 |

## Summary of the `-1,448`-cycle (`-104,486,232` product) commitment reduction

In `24857ee`, `Artifact.commitCode` executed the `12,560`-word 64-lane subtree
builder `1,024` times with a 2-word `BGEU`/`JAL` loop edge (`2,047` latch cycles),
followed by `67,593` words of upper Merkle levels `d = 15..0` (`60` loop-overhead
cycles) and `125` unused `NOP` padding words.

Under the `262,144`-word (`1 MiB`) program image ceiling, exact dynamic programming
over unroll factors `K >= 1` and per-level upper Merkle pass widths `w_d | 2^d`
(`groups_d = 2^d / w_d <= 32`) identifies `K = 4` (`1,024 / 4 = 256` exact trips,
zero remainder dispatch) as the global cycle minimum:

1. **4x `lane_loop` unroll (`-1,536` cycles):** Replicating the `12,560`-word
   64-lane body four times (`[181079..231318]`, `50,240` words) plus a direct
   2-word latch (`BGEU x14, x24, 8; JAL x0, -200964` at `[231319..231320]`) cuts
   lane-loop trips from `1,024` to `256` (`2,047 -> 511` latch cycles).
2. **Compressed `upper(15..9)` pass widths (`+88` cycles, `-36,858` words):**
   Using widths `(1024, 1024, 1024, 512, 512, 256, 256)` for `d = 15..9` and
   full single-pass unrolling `w_d = 2^d` for `d = 8..0` fits the entire
   commitment program in `262,072 / 262,144` words (`72` words spare) at `148`
   upper-loop overhead cycles (`+88` vs `60`), yielding a net certified saving
   of `1,536 - 88 = 1,448` commitment cycles.

Run `python3 verifier/check_submission.py submission` and `python3 scripts/run.py`
for `product`, or `submission-pareto` and `--track pareto` for `pareto`.
