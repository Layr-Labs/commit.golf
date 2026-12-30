# 64→32 opening with shared addresses

This change builds on PR #1096, submission `40015a46-cea1-4b26-8563-b44e8ef06dcc`.
It saves five cycles on each of 128 opening records. The commitment and check
images, oracle call counts, wire format and proof length are unchanged.

| Metric | #1096 | This candidate |
|---|---:|---:|
| Commitment cycles | 1,195,640,008 | 1,195,640,008 |
| Opening cycles | 87,176 | 86,536 |
| Total prover cycles | 1,195,727,184 | 1,195,726,544 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,049,351,424 | 79,798,006,640,384 |

The opening image uses zero-based 32-bit word indices.

- **Row source, −1.** Word 3018 adds the row base in `x31` to the hole
  offset once. The inverse and buddy loads compensate for the 176-byte bias.
  Word 3055 now forms the first row address with one addition.
- **Height 1, −1.** Word 3059 sets `x26` to 2080. XOR at 3109 inserts the
  scratch base and flips the sibling bit in one instruction. Words 3168,
  3184 and 3203 subtract 32 from their displacements.
- **Heights 5–7, −3.** Word 4409 sets the first block cursor to the even
  height-6 root. All four paths through 3205–3217 place the height-5 source
  in `x3` and the height-6 sibling address minus 32 in `x27`. The height-5
  writer consumes `x3` before reusing it. The height-6 writer reads directly
  through `x27`. Word 3258 or 3260 adds or subtracts the stride from `x6`.
  One extra instruction in each branch replaces the old cursor copy and
  three-instruction height-6 locator.

The certificate in `Solution.lean` targets the generated artifact for the
512-bit compression input and 30-cycle permutation track.
