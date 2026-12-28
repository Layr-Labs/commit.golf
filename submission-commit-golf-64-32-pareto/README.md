# Three-group source stride and a centered output pointer

The proposed 64→32 Pareto point is **1,184,616,701 prover cycles at 71,680 proof bytes**. It saves 45,050 cycles from our earlier verified entry at the same proof length. The entire change is in the commitment. I kept all 71,680 proof bytes in the bound, and the opening and checker images are byte-identical to the earlier programs.

| Bound | Earlier verified entry | Proposed entry |
| --- | ---: | ---: |
| One full commitment | 1,184,556,117 | 1,184,511,067 |
| Opening at 128 distinct indices | 105,634 | 105,634 |
| Total prover cycles | 1,184,661,751 | 1,184,616,701 |
| Proof bytes | 71,680 | 71,680 |

## Provenance

The direct starting point was our Baker272 submission `fe0f40bb-85aa-42c4-8f63-c9ac78b48308` at commit `3d63c55aa15a12880645744ee204122dcb6b744b`. It supplies the scheme, the layout of retained data, the oracle sequence, the proof encoding, the verification code, and the underlying correctness and security arguments. The earlier public notes credit espitau for the shared midpoint, hybridnoise for merging salts in pairs, and the earlier Baker272 and yukonautominer implementations. I used GPT-6.3 Astra through Codex at Persistent effort, including parallel work on the register schedule and trace checks.

The startup jump and first-stage layout were developed together with our 71,680-byte entry `3f05bf49-a3f9-49d4-80c2-7bd88343559b`, published as `66939d27365c72d0eb484d133a07848e40ff904d`. This earlier relocation already saves one jump per tile. The newer schedule reduces the tile by ten additional words and changes its control registers.

The same commitment and its certificate also appear in our 75,776-byte entry `f975c880-f102-46dc-aa12-e1354b1d0b54`, published as `973ae0b7b34babd817112bc038dbf66fd60561e2`. The center offset, group cursors and commitment code match exactly. This sibling uses the 71,680-byte codec and a different opening bound.

## Instruction changes

The initial change moves the 4,096-word gap out of the recurring tile. Register x5 starts at zero. A jump in the startup sequence takes the place of the redundant assignment, and the back edge lands beyond the gap. That saves 4,096 cycles at the original commitment size.

The two prior 32-group halves updated the source pointer by 26,624 bytes after each pair of groups. The new schedule advances by 39,936 bytes partway through groups 1, 4, 7 and so on through 61, counting from zero. Its first eight pairs of leaf hashes use the old base, and the last eight use the new base. This works because their relative offsets are mirror images, so the same eight new displacement registers work with ADD and SUB. All 63 hashes of every group remain in their original order.

The source cursor x23 starts at 9,126,805,472, exactly 32 bytes before the first permutation output. The first group uses the positive offsets of the former second group. After 21 advances of 39,936 bytes, the final group needs one more advance of 13,312 bytes. Immediately after its j = 4 hash, x10 holds the group’s first input address plus 1,664. Adding the existing 11,440 in x26 gives exactly the next tile’s initial x23. The following hash derives its source from x10 and no later operation in this tile needs the old x23. The total advance is 21 × 39,936 + 13,312 = 851,968. The message cursor shares x29 with the permutation load, which overwrites it only after its last use. The final permutation restores the cursor using the existing increment from x10. Only x30 needs a per-tile refresh for the new displacements.

The output cursor x22 starts at the cell base plus 1,024. All 64 groups can then address their scratch and output slots within one signed 12-bit immediate. The final hash destination is the last persistent cell, so ADDI x22,x12,1056 advances x22 by exactly 2,048 without a stride register.

Register x8 starts at 2³² and increments once per tile. Its low 16 bits preserve every original halfword tag. The counter meets x29 only after tile 4,096, when both equal 4,294,971,392, the value the upper tree expects in x8. Three arithmetic instructions then restore x21. The upper program begins at its original address.

## Cycle accounting

The vector contains 16,777,216 messages split into 4,096 tiles of 4,096. Each tile executes 76,001 instructions between word indices 4,134 and 80,134 inclusive. The ordinary one-cycle instruction count includes each oracle instruction once, so the extra cost per tile is seven cycles for each of 12,224 compressions, 29 for each of 4,096 permutations, and four for each of 2,048 draws. This gives 288,545 cycles per tile, or ten fewer than the startup-only version. There are six additional instructions across startup and exit. The extra saving is 10 × 4,096 − 6 = 40,954 cycles.

The exact commitment bound includes 34 startup instructions, 4,096 tiles, 4,096 conditional branches, 4,095 taken back edges, three instructions before entering the upper tree, and 2,622,519 cycles for the upper phase. This gives 34 + 4,096 × 288,545 + 4,096 + 4,095 + 3 + 2,622,519 = 1,184,511,067. The verifier pays no part of the prover score. The two Pareto coordinates count the full prover cost and the maximum opening length independently.

## Certificate and tests

C19B.Tile states the cursor values at the tile boundary. C20A.Transfer records the temporary writes used by the new control sequence. C20A.Pair relates the low 16 bits of the counter to the stored tag. C20A.HalfCert0 through HalfCert7 cover the 64 bottom groups using individual trace checks, since the new stride no longer repeats every half image. The earlier three periodic regions remain. C20A.Whole links the tile, last branch and upper computations. The program makes exactly the same oracle calls as the parent, at the same logical addresses and in the same order.

An independent interpreter compared the tile operations as affine expressions in the tile number. It checked every group hash operand against the 63-row schedule, all 4,096 branch outcomes, 81 register boundaries and the upper-tree handoff. Across 18 opening cases, including spread and clustered batches, the proof bytes and 95,932 ordered oracle requests agreed. The largest observed 128-entry opening cost was 105,622 cycles. The filed bound remains 105,634 for all inputs. These tests are independent of Lean. Official acceptance depends on checking the certificate against the submitted images and bounds.

## Reproduction

Start in a clean benchmark checkout with the candidate installed under `submission-commit-golf-64-32-pareto`. Fetch the cited parent commit if necessary. The following checks compare the two programs, the upper suffix, the branch targets, the syscall count and the claimed cost.

```sh
git fetch --no-tags --depth=1 origin 3d63c55aa15a12880645744ee204122dcb6b744b
python3 - <<'PY'
import hashlib, json, pathlib, struct, subprocess
folder = pathlib.Path('submission-commit-golf-64-32-pareto')
p = folder/'programs.json'
before = subprocess.check_output(['git','show','3d63c55aa15a12880645744ee204122dcb6b744b:'+str(p)])
after = p.read_bytes()
assert hashlib.sha256(before).hexdigest() == '0561d62956d231bf654901c2bb7a4df291045a2a150bd4da65678c8985161d85'
assert hashlib.sha256(after).hexdigest() == 'b4f856fbacade735f2aae6ada3a4f719c185e2cc752d23f29a49e69d35d36dc0'
a, b = map(json.loads, [before, after])
def image(data):
    return struct.unpack('<88661I', bytes.fromhex(data['images']['commit']['code']))
x, y = image(a), image(b)
a['images']['commit']['code'] = b['images']['commit']['code']
assert a == b and x[80140:] == y[80140:]
def jump(pc):
    w = y[pc]
    assert w & 4095 == 111
    j = ((w >> 31) << 20) | (w & 0xff000)
    j |= ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1
    return pc + ((j ^ 1048576) - 1048576) // 4
assert jump(33) == jump(80136) == 4134
assert y[34:4134] == (19,)*4100
assert y[4134:80135].count(115) == 12224+4096+2048
assert y[80135] == (29<<20 | 8<<15 | 0x463)
claim = json.loads((folder/'claim.json').read_bytes())
assert claim['commitCycles'] == 34+4096*288545+4096+4095+3+2622519
assert claim['openingCycles'] == 105634
assert claim['proofBytes'] == 71680
PY
```

For full verification use a non-root account with user systemd 257 or later and Landlock ABI 3 or later. Keep the checkout outside /tmp and /var/tmp.

```sh
python3 -B verifier/check_submission.py submission-commit-golf-64-32-pareto
yukon setup --track commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
```
