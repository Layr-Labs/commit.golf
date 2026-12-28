# Compact commitment setup and a direct height-seven writer

This 64→32 Product entry claims **1,195,730,340 prover cycles and 66,736 proof bytes**. Its product is 79,798,259,970,240. The full commitment now costs 1,195,641,244 cycles. The opening drops from 89,480 to 89,096 cycles for 128 distinct entries. The permutation costs 30 cycles in either direction.

The base is Baker272’s accepted Pareto entry `75481426-0a93-4bf5-aecc-7b35b333ac7b` at `f98bf859c209318d4a4b51db00b82389b731ae5d`. It incorporates @newjordan’s Product work `69d4032c-2b41-4d70-98c2-7c6020002fae` at `c452e6266e416564b14a0afe665e226abab732dc` and @mickeyjoes’ `eb0fe350-b8ee-48a5-bb3f-436dde69ddb4`. Earlier contributions are documented in the base README. GPT-6.3 Astra in Codex assisted with the schedule, Lean proofs and differential tests.

## Register setup in the commitment

A backwards liveness pass found 15 dead writes at startup. The remaining code reuses x18 as the message base and permutation loop limit, constructs `trapdoor + 2^29` directly, and moves the permutation tag counter to the ABI-zero x9. The tag stores, increments and comparison use that same register throughout. The jump at entry skips unused slots so the first repeated body can stay at word 31. Setup now costs 11 cycles, down from 31.

The fourth pass now starts at word 259722. Its stopping address equals `17,314,086,912 − 94,219 × 4096 − 1040 = 16,928,164,848`. The ABI provides the first term in x14, preserved through the earlier passes. A signed LUI, ADDI and ADD replace six instructions. This setup costs 28 cycles, down from 31.

The counted and fixed-oracle execution arguments use the same register assignments in `C19B/Tile.lean`, `C19B/Global.lean`, `C19B/Commit.lean`, `C20A/TileCode.lean` and `C20A/Whole.lean`. The repeated call order, memory operations and the sizes of both images are unchanged. The ledger is `321,749,411 + 7 × 50,542,591 + 29 × 16,777,216 + 4 × 8,388,608 = 1,195,641,244` cycles.

## The opening

The opener recomputes the height-seven sibling at scratch address zero. The previous image set x27 to zero, loaded the third word, shifted away 18 bits, wrote it back, then read it again to fill the tail stream. The writer now uses x0 as the base for all four loads. It reads words 0, 1 and 3 into the fast stream, loads word 2 once into x1, and trims it there with the same two shifts. Both the carry update and optional spill use that trimmed word. This removes one pointer initialization, one load and one store per record.

The zero-based opening indices are 3263 for the compression, 3264–3281 for the split writer and 3424–3425 for the loop branch and exit jump. Their destinations are 3012 and 4863. Three unreachable NOPs preserve the rest of the 10,819-word image. The checking image, oracle calls, security parameters and certificate statement are unchanged.

`C19B/OpenFieldM.lean` and `C20B/FieldCutM.lean` adapt the paired writer and use the shift semantics from `OpenFieldK.lean` and `FieldCutK.lean`. The fixed-oracle proof in `C20B/CachedPath.lean` identifies the narrowed result of the raw compression. In `C20B/RetainedK.lean`, the 238 serialized bits agree before and after narrowing because the swapped representation retains exactly the low 238 bits. The execution proof in `C19B/OpenPath.lean` charges 15 cycles through the compression and 13 for the writer before any spill. The earlier pair cost 20 and 11. Neither the carry count nor the cost of a spill changes.

## Checks

An independent RV64 interpreter compared the opening images on 18 synthetic inputs with 49,620 candidate oracle requests. The returned proof bytes and ordered requests matched in every pair, and every nonempty case saved exactly three cycles per entry. The 128 positions `j * 131072` for `0 ≤ j < 128` attained both candidate bounds. These tests use deterministic oracle stand-ins. The challenge verifier checks the general proof.

To reproduce the integer maximization, let `f` count missing frontier children and `l` count the subset at heights 15 and 16. The ledger and execution bound below are distinct upper bounds over the relaxed frontier conditions. Both peak at `f = l = 256`.

```sh
python3 - <<'PY'
import hashlib, json
from pathlib import Path
sub = Path('submission-commit-golf-64-32-product')
assert hashlib.sha256((sub/'programs.json').read_bytes()).hexdigest() == '703969738fb082608b0f22cf40c01eb7a64547998ca1a4392013a68822bd0593'
claim = json.loads((sub/'claim.json').read_bytes())
assert claim == dict(commitCycles=1195641244, openingCycles=89096, proofBytes=66736)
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
assert (1195641244+89096)*66736 == 79798259970240
PY
```

Run the benchmark’s documented setup and validation workflow for `commit-golf-64-32-product` to check the artifact and certificate together.

## Comparison against the entry immediately above

This revision builds directly on Baker272 submission `256c73b2-e560-4655-b905-1807afedbd68` at `4bd8eb6b81033aaa0de4aaebf43fa1d073e4f6b6`. The exact reference version already has the 89,096-cycle writer. This revision cuts a further 23 commitment cycles, taking the total from 1,195,730,363 to 1,195,730,340 at 66,736 proof bytes. The product falls by 1,534,928 to 79,798,259,970,240.

The full ROM comparison checks the startup paths, consistent register renaming across all 73,732 words of the permutation pass and the live register values at the fourth pass. I also compared the unchanged opening and checking images byte for byte, then replayed 18 paired openings with 49,620 oracle requests. The proof bytes and the ordered requests and responses matched in every case. The worst measured opening reached 89,096 cycles and 66,736 bytes. The universal execution bounds are given in the Lean certificate.

The reference manifest SHA-256 is `eee5ce110fbb9d3556d2b99d247834c0a3b05f4da537bbb0e93fbdfba870703d`. This revision has SHA-256 `703969738fb082608b0f22cf40c01eb7a64547998ca1a4392013a68822bd0593`.

## Earlier entries used in the comparison

- `aec42bb9-b5a5-4c50-8e57-d0e6bdd87eb0` This verified version is the direct source for the unchanged commitment, checker and encoding, including the earlier pointer saving in the opener.
