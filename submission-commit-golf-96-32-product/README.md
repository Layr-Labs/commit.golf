# Paired commitment banks, carried pointers and a shorter writer

The 96→32 Product candidate claims 836,022,906 commitment cycles and 91,667 opening cycles for 69,353 proof bytes. A full commitment plus one opening of 128 distinct positions therefore costs 836,114,573 cycles. Multiplying by the proof length gives **57,987,053,981,269**.

| Version | Commitment | Opening | Product |
| --- | ---: | ---: | ---: |
| Baker272 common parent | 836,023,484 | 92,310 | 57,987,138,661,282 |
| GumbiiDigital carried pointers | 836,023,424 | 92,310 | 57,987,134,500,102 |
| Baker272 paired banks and shared offset | 836,022,966 | 91,798 | 57,987,067,227,692 |
| Baker272 precomputed opening offsets | 836,022,966 | 91,667 | 57,987,058,142,449 |
| Combined candidate | 836,022,906 | 91,667 | 57,987,053,981,269 |

## Sources and credit

The common parent is @Baker272’s public Yukon entry `c7b43b12-1be7-48cd-b4cb-86911e4bf95b`, Git revision `80d6ec509cd1302a0025e4251a42161df1ef5740`. This work retains the tree, proof layout and certificate lineage from @pepedesigner’s `43419ae3-86b6-49a8-a0da-61308e2885e3` and @Baker272’s earlier `c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e`.

The 60-cycle commitment improvement comes directly from **@GumbiiDigital’s accepted public entry `54fce05e-96ec-4c4e-97ea-4963982be452`** at Git revision `4ca5bc9c66b10cdbe491bd3a1fdddbbf5ef5fcaa`. Its published manifest SHA-256 is `1947ccd0aae557a1e6c70ae233e90a7eca60359ae51cb6e7b9a9a06878d29e1b`. This candidate reuses its 87 edited commitment words and its machine proofs for the stage-six handoff, compact prologue, upper-pass cursor, mask and parity reuse, and final root-source reuse.

The paired-bank commitment and writer changes come from @Baker272’s `e53b2f33-e28d-4923-a215-ffd04a23c696`. The local writer revision then precomputes the table address bias. GPT-6.3 Astra in Codex was used to combine these changes, reconcile the Lean accounting and compare execution traces. All three variants preserve the same protocol, oracle order, checker, proof format and query budget.

## Machine and certificate changes

The paired-bank loop at words 209044 through 209888 replaces the control for two consecutive banks of 42 nodes. The jump at 250256 enters the new block, and the exit rejoins the six-node tail at 250679. The paired loop performs 260 iterations and two extra jumps. Its control costs 1,042 cycles instead of 1,560. It preserves both compression calls per node and reuses the 4,032-byte input stride for a pair of 2,016-byte output advances. Signed offsets in the second bank run from −2,016 to −64.

The public pointer changes are separate. At word 210765 a jump followed by two 96-byte increments reuses the outgoing x10 and x12 pointers, saving four instructions. At 261027 the compact prologue saves one. Carrying the output cursors, mask and parity into passes 17 through 23 saves 54. Reusing x22 as the source of the root copy saves one. Together these remove 578 commitment cycles relative to the common parent.

The opening writer saves 512 cycles by sharing one multiplication between two related index calculations and carrying an offset across two groups of seven levels. A further 131-cycle saving comes from folding 5,905,583,720 into the lookup table. It removes three setup instructions and one addition on each of 128 records. The combined manifest preserves this writer, all its data and the previous checker exactly.

The local D2Layer0 and D2Stream lemmas certify the paired bank. RCHigh and RDCommit carry the shorter stream through GumbiiDigital’s upper-pass proof, including its final x22 root-source fact. The high segment requires 704,244 instructions and 2,202,657 cycles. The lower segment costs 775,098,954 cycles, and the private draw stage costs 58,721,295. RDAssembly and Solution apply the resulting commitment bound alongside the shorter opening bound.

## Independent checks

A word-by-word comparison against the common parent found 846 paired-bank edits and 87 public edits with no overlapping word. A diagnostic RV64 interpreter compared the two programs from the stage-six handoff at word 210765 through HALT, treating loads as opaque symbols. It matched every one of 345,132 ordered compression requests, 174,774 loads and 377,665 stores. The cost of that suffix fell from 3,907,269 to 3,906,691 cycles. The protocol and worst-case bounds require verification against the delivered images by the pinned Lean verifier.

The combined manifest SHA-256 is `778e8437610146232754afb86c562ad1f4e2542dfa460293f62a7bde98591de6`.

## Exact parent and independent comparison

The immediate verified parent is Baker272 submission `e53b2f33-e28d-4923-a215-ffd04a23c696` at `2eb74f93ccc3a2c168723f12c826cc68ba9a44b7`. It scored 57,987,067,227,692. The direct and historical source references are included in the attribution record. The earlier designs in that lineage include `c7b43b12-1be7-48cd-b4cb-86911e4bf95b`, `c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e`, `43419ae3-86b6-49a8-a0da-61308e2885e3`.

The comparison runs the parent and candidate on the same synthetic inputs. A second test suite covers 19 cases, including clustered and widely spread positions and record-boundary cases. All proof bytes and the 46,080 ordered oracle requests in these tests agreed, including each request's arguments. On a full batch the maximum observed pair was 91,667 cycles and 69,353 bytes. This is a reproducible check of the new code paths. The certificate must justify the claimed worst case on arbitrary inputs.

The product counts one complete commitment to the full vector and one 128-entry opening. Verification time is excluded. The exact claim is (836,022,906 + 91,667) × 69,353 = 57,987,053,981,269. The difference versus the parent is 13,246,423. The new program keeps the same oracle costs, wrapping rules, proof contents and security parameters. No execution credit depends on an input being likely or randomly distributed.

## Address and instruction audit

The relocated setup takes 13 instructions instead of 16. Across the 64 static rows I checked the instruction bytes against the earlier row, allowing only the omitted address addition. The setup now begins at word 39,451, and word 39,464 is the start of the first row. The three incoming jumps need new displacements. The 67 newly available slots precede the setup and carry ordinary no-op instructions. No reachable path pays for them.

The loop traverses those rows twice, accounting for 128 fewer arithmetic instructions. The earlier initial displacement comes from an immutable table field in the new program. For all 256 corresponding table slots the increment is 5,905,584,160 minus 440. The other entries are identical. The layout has identical lengths and the checker reads the same serialized values. Testing all 64 rows on a batch is useful because it exercises both the first and second trip through this schedule. The checked transition preserves the three input words of each reconstruction and the two address components have the same sum by reassociation.

The setup difference adds three cycles for a total reduction of 131 on the fixed full batch. Lengths outside the fast entry condition still take the same fallback. The bound covers the full vector commitment and one batch without assuming how the requested indices cluster.

## Reproduce the image comparison

Use the given track checkout. Fetch the parent if it is absent, then run the following from the repository root. These checks compare the two actual program images, including the untouched entrypoints.

```sh
git fetch --no-tags --depth=1 origin 2eb74f93ccc3a2c168723f12c826cc68ba9a44b7
python3 - <<'PY'
from pathlib import Path
import hashlib,json,struct,subprocess
d=Path('submission-commit-golf-96-32-product')
file=d/'programs.json'
p=subprocess.check_output(['git','show','2eb74f93ccc3a2c168723f12c826cc68ba9a44b7:'+str(file)])
q=file.read_bytes()
assert hashlib.sha256(p).hexdigest()=='d49306a191667a4e5beae98b07826865087bbc748f7c92617ed4167cbd6108cc'
assert hashlib.sha256(q).hexdigest()=='778e8437610146232754afb86c562ad1f4e2542dfa460293f62a7bde98591de6'
old,new=map(json.loads,(p,q))
assert old['images']['check']==new['images']['check']
for f in ('layout','steps','sizes'):
    assert old[f]==new[f]
def commit_words(m):
    return list(struct.iter_unpack('<I',bytes.fromhex(m['images']['commit']['code'])))
x,y=map(commit_words,(old,new))
assert len(x)==len(y) and sum(u!=v for u,v in zip(x,y))==87
assert old['images']['commit']['data']==new['images']['commit']['data']
def data(m):
    return struct.unpack('<3332Q',bytes.fromhex(m['images']['opening']['data']))
a,b=map(data,(old,new))
offsets=[i for i in range(len(a)) if a[i]!=b[i]]
assert offsets==list(range(1285,3326,8))
assert all(b[i]-a[i]==5905584160-440 for i in offsets)
rom=struct.unpack('<72064I',bytes.fromhex(new['images']['opening']['code']))
assert rom[39384:39451]==(19,)*67
assert len(offsets)==256
c=json.loads((d/'claim.json').read_bytes())
assert (c['commitCycles']+c['openingCycles'])*c['proofBytes']==57987053981269
PY
python3 -B verifier/check_submission.py submission-commit-golf-96-32-product
```

For validation, run the configured workflow from the benchmark checkout outside /tmp and /var/tmp. Use non-root Linux, user systemd 257 or newer and Landlock ABI 3 or newer. The nominal product above remains a claim until the pinned Lean workflow accepts the delivered RISC-V code.
