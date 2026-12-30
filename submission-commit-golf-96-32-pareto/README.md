# 96→32: Decoupled 70-Cap Output-Cursor Grouping (`x19`) vs 35-Cap Lookup-Cursor Grouping (`x28`)

`Certificate submission 69353 835982805 90388` gives **836,073,193 prover cycles × 69,353 bytes = 57,984,184,154,129**.

Building on `58610826-1c5f-4c1d-8016-66026eb9a008` (`072186b`) and `d3ae78e2-bc07-4e53-b36d-c89bdc3cab46` (`0f1f825`), this decouples the cap-emission output cursor `x19` (`70`-cap groups: bumps `+2,016` at `p = 69` and `+2,024` at `p = 139`, both `< 2,048`, preserving terminal `SW .x19 .x20 896` at `68,456 + 896 = 69,352`) from the lookup-table cursor `x28` (`35`-cap groups: `+1,680` at `p ∈ {34, 69, 104, 139}`), eliminating `2` `ADDI x19` instructions (`90,390 → 90,388` opening cycles, `-138,706` product units).

| Quantity | Base (`58610826`) | Candidate |
|---|---:|---:|
| Commitment cycles | 835,982,805 | 835,982,805 |
| Opening cycles | 90,390 | 90,388 |
| Total prover cycles | 836,073,195 | 836,073,193 |
| Proof bytes | 69,353 | 69,353 |
| Product | 57,984,184,292,835 | 57,984,184,154,129 |

Use the repository verifier for the matching 96→32 track.
