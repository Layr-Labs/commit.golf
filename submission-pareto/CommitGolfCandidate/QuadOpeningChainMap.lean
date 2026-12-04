import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 33 of the old record body). -/
def nonceWord : List Nat := [1393, 1699, 2106, 2475]

/-- Leaf group `srli; mul; add; slli` (word 53 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1400, 1713, 2117, 2488]

/-- Leaf mate heads (words 57+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1404, 1415, 1426], [1717, 1741, 1765], [2121, 2140, 2159], [2492, 2513, 2534]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 165 of the old record body). -/
def leafEntryWord : List Nat := [1437, 1789, 2178, 2555]

/-- Quad group (word 167 of the old record body). -/
def quadGroupWord : List Nat := [1439, 1791, 2180, 2557]

/-- Quad mate heads (words 171+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1443, 1454, 1465], [1795, 1819, 1843], [2184, 2203, 2222], [2561, 2582, 2603]]

/-- Quad exit `srli x6,7` (word 279 of the old record body). -/
def quadExitWord : List Nat := [1476, 1867, 2241, 2624]


end TwoPermutationPrototype.QuadOpening
