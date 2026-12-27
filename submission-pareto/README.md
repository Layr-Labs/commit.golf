# W64: striped sibling cache

| Commit cycles | Opening cycles | Proof bytes | Product | Pareto |
| ---: | ---: | ---: | ---: | ---: |
| 502,898,822 | 136,047 | 72,159 | 36,298,493,112,171 | [503,034,869, 72,159] |

The base is `d5a586e3-e420-43d9-9166-ee730ff3fae4`. Only the commitment and
opening code change in the manifest. The checker, interface, proof format,
permutation and compression semantics are unchanged.

`W64Slots` keeps the depth-16 root and four depth-20 digests per group.
For each half `b` of the group `g`, the first two cells starting at
`g + 4194304 + 131072 * (2*b + g%2)` retain local nodes `16+8*b` and
`17+8*b`. A third cell is temporary. Groups of opposite parity use different
stripes; the next group of the same parity can borrow that third cell without
writing either retained digest. The stripes fit between the replay heap and
the quartet replies. `W64GroupWalk` proves the separation, `W64BlockContent`
propagates the retained values, and `W64Serialize` relates them to the exact
trapdoor. The six extra initialization instructions are offset by one saved
instruction: a signed negative 32-page displacement also supplies the root mask.

The opening code dispatches on five path bits and one group parity bit. In
the largest of five sibling reductions, the first pair of depth-20 digests
is read from the cache instead of recomputed. `W64ReplayRow` checks the live
scratch tags and sibling coverage. `W64ReplayScratch` models even malformed
trapdoors, without assuming cached and recomputed digests agree.
`W64VirtualBase` identifies the cached values on the honest commit path.

Each full-batch position costs five dispatch instructions, a 177-instruction
variant and the seven extra cycles on each of 51 compression calls. Including
the final two latch instructions, replay costs `128*(5+177+7*51)+2 = 68994`
cycles. This saves 7,296 opening cycles at a net cost of five commitment cycles.
