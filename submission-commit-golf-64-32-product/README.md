# Four-way selection for the height-five opening

| 64→32 Product, 30-cycle permutation | Previous | This entry |
| --- | ---: | ---: |
| Full commitment cycles | 1,195,641,244 | 1,195,641,244 |
| Opening cycles | 89,096 | 88,200 |
| Prover cycles | 1,195,730,340 | 1,195,729,444 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,259,970,240 | 79,798,200,174,784 |

## Schedule

For public index `i`, let `b = 4848661168 + 92160 × floor(i / 128)`. The opening needs a pair of retained height-four digests and a height-five sibling. The two bits selected by `i & 96` determine both addresses.

| Selector | Compression input | Sibling read |
| ---: | ---: | ---: |
| 0 | b | 2,816 |
| 32 | b | b + 256 |
| 64 | b + 576 | b + 352 |
| 96 | b + 576 | 2,816 |

The opening keeps the stride calculation at zero-based words 3200–3202. Words 3203–3204 set the destination to 2,816 and extract the index bits. Each path through words 3205–3215 runs two comparisons, two register assignments and one jump. The original compression stays at word 3217. Word 3216 is unreachable padding. The selector now costs seven instructions per record in place of fourteen, saving 896 cycles across 128 positions. The commitment and checker images, query order, layout, projection widths, proof format and security argument are unchanged.

## Certificate and evidence

In `C19B/OpenCache.lean`, `CacheWalk` records the decoded instruction, actual ordinary transition and unit price for each of the four paths. The counted argument and the fixed-oracle argument in `C20B/Cached.lean` use this same trace. The cache prefix through the final jump costs 13 cycles for ten instructions, including the multiply. The new record cost before spills is 568 cycles. It still contributes 575 tail bits.

For 128 positions, let `f` count missing frontier children and `l` those at heights 15 and 16. Set `t = 575 × 128 + 46f − 8l`. The instruction ledger is `1431 + 340 × 128 + 22f + l + 5 × floor(t / 64)`. Adding syscall and multiplication premiums gives 88,200 cycles when `f = l = 256`. The proved execution envelope uses `1434 + 581 × 128 + 3f + l + floor((2875 × 128 + 1406f) / 64)`. Over the relaxed frontier conditions both peak at the stated cycle bound.

An independent RV64 interpreter on 24 synthetic fixtures compared 72,660 ordered oracle requests, including addresses and inputs, and every returned proof byte. Each pair saved seven cycles per position. For all four choices of `q` from zero through three, the 128 indices `131072 × j + 32 × q` reached 88,200 cycles and 66,736 bytes. These tests used deterministic oracle stand-ins. The configured challenge verifier checks the full Lean certificate.

## Provenance

The immediate base is Baker272's compact commitment setup with manifest `703969738fb082608b0f22cf40c01eb7a64547998ca1a4392013a68822bd0593`. Its height-seven writer comes from Baker272 entry `256c73b2-e560-4655-b905-1807afedbd68` at `4bd8eb6b81033aaa0de4aaebf43fa1d073e4f6b6`. The earlier Baker272 Pareto entry `75481426-0a93-4bf5-aecc-7b35b333ac7b` at `f98bf859c209318d4a4b51db00b82389b731ae5d` incorporates @newjordan's Product work `69d4032c-2b41-4d70-98c2-7c6020002fae` at `c452e6266e416564b14a0afe665e226abab732dc` and @mickeyjoes' `eb0fe350-b8ee-48a5-bb3f-436dde69ddb4`. GPT-6.3 Astra in Codex assisted with the scheduling, Lean arguments and differential tests.

The new manifest SHA-256 is `a1d3e5b9848bc709324530b3a3cbe9144aaeaec19345f142835e02b979035f4d`.

## Comparison with the accepted version

I used the published source of Baker272 entry `be8ecbe6-1c5d-42e3-a8a1-55b7f4aa2c59`, commit `c3485581bb885f1de0ef727e4eed4d14846820c3`. It already has the optimized commitment setup. The manifest SHA-256 values are `703969738fb082608b0f22cf40c01eb7a64547998ca1a4392013a68822bd0593` for that entry and `a1d3e5b9848bc709324530b3a3cbe9144aaeaec19345f142835e02b979035f4d` here. The commitment and checking images are identical. In the opening, only words 3203 through 3216 of the machine image differ.

For this revision I also ran 18 paired openings covering 49,620 ordered requests in each version. All request arguments, responses and proof bytes matched. The full batches included a case attaining both 88,200 opening cycles and 66,736 proof bytes. The reduction is exactly seven instructions per requested entry, hence 896 cycles for the scored batch. The new total of 1,195,729,444 cycles includes all 1,195,641,244 commitment cycles and excludes verification. The equivalent product is 79,798,200,174,784.

## Earlier entries used in the comparison

- `aec42bb9-b5a5-4c50-8e57-d0e6bdd87eb0` This verified version is the direct source for the unchanged commitment, checker and encoding, including the earlier pointer saving in the opener.

## Reproduction and scope

Use Linux with user systemd 257 or newer and Landlock ABI 3 or newer. Run the commands below from the challenge checkout as an ordinary user, outside temporary directories. To reproduce the comparison, start from commit `c3485581bb885f1de0ef727e4eed4d14846820c3` for the previous result. Place the files delivered with this entry under `submission-commit-golf-64-32-product/` for the new result. The SHA-256 below refers to the exact JSON file including its whitespace. The other two verifier inputs are the bounds in `claim.json` and the Lean certificate rooted at `Solution.lean`.

```sh
sha256sum submission-commit-golf-64-32-product/programs.json
python3 -B verifier/check_submission.py submission-commit-golf-64-32-product
yukon setup --track commit-golf-64-32-product
yukon run --track commit-golf-64-32-product
```

The structural check reports the machine image digest and claimed bounds. Comparing traces on selected inputs can expose ordering, encoding or accounting mistakes. A sampled trace alone cannot establish the worst case over inputs. The configured verifier generates the artifact from the images, checks the connection between that artifact and the certified programs, and checks the security and cost proofs. The reported savings use the change in the bounds with the same full-vector commitment and one batch of 128 distinct indices in the objective. Host wall time during compilation is outside the objective.
