# 64→32 opening with a shared scratch buffer

V3 saves two RV64 instructions on each of 128 opening records. Its direct
dependency is V2, submission `d7a41dd4-73b6-4aa5-a3db-75897762acaf`.

| Metric | V2 | V3 | Change |
|---|---:|---:|---:|
| Proof bytes | 66,736 | 66,736 | 0 |
| Commitment cycles | 1,195,640,008 | 1,195,640,008 | 0 |
| Opening cycles | 86,536 | 86,280 | −256 |
| Prover cycles | 1,195,726,544 | 1,195,726,288 | −256 |
| Product | 79,798,006,640,384 | 79,797,989,555,968 | −17,084,416 |

## How the two instructions disappear

Both parity paths use address 1024 for the 200-byte inverse output. The even
path reads its salt at 1208 and 1216, and the odd path at 1024 and 1032. Once
the writer has copied the salt, the first row can overwrite that buffer.
Register `x12` already points to it, eliminating the row destination shift.

The 16 first-row digests occupy bytes 1024–1535. The height-one locator at
word 3109 uses `xori x27,x1,1056` to set the base bit and flip the sibling bit.
The later scratch addresses 1536, 1728 and 1792 all fit in positive 12-bit
immediates at words 3168, 3184 and 3203. No instruction has to initialize
a separate base register. Word indices start at zero.

The commitment and check images, oracle call counts and proof format are
unchanged. The certificate targets 512-bit compression and 30-cycle permutations.
