# Trimming the transient digest in the height-seven writer

This 64→32 Product entry claims **1,195,730,363 prover cycles and 66,736 proof bytes**. Its product is 79,798,261,505,168. The full commitment still costs 1,195,641,267 cycles. The opening drops from 89,480 to 89,096 cycles for 128 distinct entries. The permutation costs 30 cycles in either direction.

The base is Baker272’s accepted Pareto entry `75481426-0a93-4bf5-aecc-7b35b333ac7b` at `f98bf859c209318d4a4b51db00b82389b731ae5d`. It incorporates @newjordan’s Product work `69d4032c-2b41-4d70-98c2-7c6020002fae` at `c452e6266e416564b14a0afe665e226abab732dc` and @mickeyjoes’ `eb0fe350-b8ee-48a5-bb3f-436dde69ddb4`. Earlier contributions are documented in the base README. GPT-6.3 Astra in Codex assisted with the schedule, Lean proofs and differential tests.

## Where the cycles went

The opener recomputes the height-seven sibling at scratch address zero. The previous image set x27 to zero, loaded the third word, shifted away 18 bits, wrote it back, then read it again to fill the tail stream. The writer now uses x0 as the base for all four loads. It reads words 0, 1 and 3 into the fast stream, loads word 2 once into x1, and trims it there with the same two shifts. Both the carry update and optional spill use that trimmed word. This removes one pointer initialization, one load and one store per record.

The zero-based opening indices are 3263 for the compression, 3264–3281 for the split writer and 3424–3425 for the loop branch and exit jump. Their destinations are 3012 and 4863. Three unreachable NOPs preserve the rest of the 10,819-word image. The commitment and checking images, oracle calls, security parameters and certificate statement are unchanged.

`C19B/OpenFieldM.lean` and `C20B/FieldCutM.lean` adapt the paired writer and use the shift semantics from `OpenFieldK.lean` and `FieldCutK.lean`. The fixed-oracle proof in `C20B/CachedPath.lean` identifies the narrowed result of the raw compression. In `C20B/RetainedK.lean`, the 238 serialized bits agree before and after narrowing because the swapped representation retains exactly the low 238 bits. The execution proof in `C19B/OpenPath.lean` charges 15 cycles through the compression and 13 for the writer before any spill. The earlier pair cost 20 and 11. Neither the carry count nor the cost of a spill changes.

## Checks

An independent RV64 interpreter compared the two images on 18 synthetic inputs with 49,620 candidate oracle requests. The returned proof bytes and ordered requests matched in every pair, and every nonempty case saved exactly three cycles per entry. The 128 positions `j * 131072` for `0 ≤ j < 128` attained both candidate bounds. These tests use deterministic oracle stand-ins. The challenge verifier checks the general proof.

To reproduce the integer maximization, let `f` count missing frontier children and `l` count the subset at heights 15 and 16. The ledger and execution bound below are distinct upper bounds over the relaxed frontier conditions. Both peak at `f = l = 256`.

```sh
python3 - <<'PY'
import hashlib, json
from pathlib import Path
sub = Path('submission-commit-golf-64-32-product')
assert hashlib.sha256((sub/'programs.json').read_bytes()).hexdigest() == 'eee5ce110fbb9d3556d2b99d247834c0a3b05f4da537bbb0e93fbdfba870703d'
claim = json.loads((sub/'claim.json').read_bytes())
assert claim == dict(commitCycles=1195641267, openingCycles=89096, proofBytes=66736)
k = 128
rows = []
for f in range(257):
    for l in range(f + 1):
        if 238*f > 58880 + 8*l:
            continue
        t = 575*k + 46*f - 8*l
        wire = 392*k + 24*f + (t + 7)//8
        steps = 1431 + 347*k + 22*f + l + 5*(t//64)
        ledger = steps + 7*(29*k) + 29*k + 3*(1 + 3*k)
        bound = 1434 + 588*k + 3*f + l + (2875*k + 1406*f)//64
        rows.append((wire, ledger, bound, f, l))
assert len(rows) == 31917
assert [max(r[j] for r in rows) for j in range(3)] == [66736, 89096, 89096]
assert (66736, 89096, 89096, 256, 256) in rows
assert (1195641267+89096)*66736 == 79798261505168
PY
```

Run the benchmark’s documented setup and validation workflow for `commit-golf-64-32-product` to check the artifact and certificate together.

## Direct comparison with the previous entry

I used the verified source of Baker272 entry `aec42bb9-b5a5-4c50-8e57-d0e6bdd87eb0` at `071d38d791e56387c4492671389effd8b934047d` as the immediate parent on this track. The commitment and checker are byte-identical. The program keeps the same memory layout, opening data, randomized inputs and verification rules. The only change to execution is the local opening schedule. The register proof accounts for the scratch word by establishing the exact field bits observed by the two writer cases. The unused portion of the scratch digest is dead after this step.

The previous total was 1,195,730,747 prover cycles. A reduction of 384 cycles at 66,736 bytes lowers the corresponding product by 25,626,624 units. The proof length is unchanged for all openings. Both score calculations count one full commitment each time. Verification cycles are excluded.

I compared all proof bytes and the order, arguments and responses of 49,620 candidate oracle requests over eighteen paired interpreter executions. The full batches reached the two claimed opening bounds. The integer ledger check considered 31,917 pairs of cap occupancy counts. It compares the maxima across the entire range, since the individual cost expressions include different rounding rules. This evidence is independent of the artifact parser and does not replace the Lean verification of arbitrary executions.

The prior manifest digest is `8c4aa59a1d0be19c394a12b763d1b5e407fe2a5cad571c89a5ffc7e8b9f15824`. The new digest is `eee5ce110fbb9d3556d2b99d247834c0a3b05f4da537bbb0e93fbdfba870703d`. For each published entry the manifest digest binds all three program images. The public parent can be retrieved with `git fetch --no-tags --depth=1 origin 071d38d791e56387c4492671389effd8b934047d` and the directory `submission-commit-golf-64-32-product` from that revision. Check the claimed byte equality on the commitment and checker images and the opening data before invoking the pinned workflow.
