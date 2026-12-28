# W64 opening with a precomputed sibling pivot

| Commit cycles | Opening cycles | Proof bytes | Product | Pareto |
| ---: | ---: | ---: | ---: | ---: |
| 502,898,822 | 135,920 | 72,159 | 36,298,483,947,978 | [503,034,742, 72,159] |

Based on Yukon submission `452095ec-df52-4465-a709-873c34fa7dbb`. Only the opening
code changes in the manifest. The commitment, checker, interface, proof format,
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

The opening prologue now starts one word earlier and adds the 32 KiB pivot
offset to x28 once. All 64 variants use that adjusted base, removing one
addition per position. Their entry addresses stay fixed. The empty path still
branches directly to the empty writer.

Each full-batch position costs five dispatch instructions, a 176-instruction
variant and seven extra cycles on each of 51 compression calls. Including
the final two latch instructions, replay costs `128*(5+176+7*51)+2 = 68866`
cycles. The extra initialization costs one cycle, saving 127 cycles per batch.
