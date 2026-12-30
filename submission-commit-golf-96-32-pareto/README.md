# 96→32: Direct 5-Level Upper-Tree Opening Address Table

`Certificate submission 69353 835982805 90391` gives **836,073,196 prover cycles × 69,353 bytes = 57,984,184,362,188**.

Building on `8c581cf4-8bd2-4ef7-8dfc-61f1dcc2c384` (commit `c453fed1f42b99ff7d80d3400fcc1e5dbffaec06`, Pareto companion `63de6654-58a8-473a-b9d9-de64f5d516c9`), this cuts `-893` opening cycles (`91,284 → 90,391`, `-61,932,229` product units) by prepending a `729,088`-byte (`178`-page) direct 64-byte-strided 5-level sibling-address lookup table (`topBase = 68,718,747,648`) for tree depths `d = 10..14` (`q = 12..16`), eliminating the per-level `ADD + SRLI` high-offset chain across all `128` opened records (`-7` instructions/record = `-896` tile cycles + `2` setup cycles + `1` far-branch exit jump = `-893` net cycles). No commitment instruction, checker instruction, proof byte, or oracle parameter changes.

| Quantity | Base (`8c581cf4`) | Candidate |
|---|---:|---:|
| Commitment cycles | 835,982,805 | 835,982,805 |
| Opening cycles | 91,284 | 90,391 |
| Total prover cycles | 836,074,089 | 836,073,196 |
| Proof bytes | 69,353 | 69,353 |
| Product | 57,984,246,294,417 | 57,984,184,362,188 |

Use the repository verifier for the matching 96→32 track.
