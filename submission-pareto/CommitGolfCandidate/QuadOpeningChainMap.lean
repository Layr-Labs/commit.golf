import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 33 of the old record body). -/
def nonceWord : List Nat := [1394, 1704, 2115, 2488]

/-- Leaf group `srli; mul; add; slli` (word 53 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1401, 1718, 2126, 2501]

/-- Leaf mate heads (words 57+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1405, 1416, 1427], [1722, 1746, 1770], [2130, 2149, 2168], [2505, 2526, 2547]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 165 of the old record body). -/
def leafEntryWord : List Nat := [1438, 1794, 2187, 2568]

/-- Quad group (word 167 of the old record body). -/
def quadGroupWord : List Nat := [1440, 1796, 2189, 2570]

/-- Quad mate heads (words 171+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1444, 1455, 1466], [1800, 1824, 1848], [2193, 2212, 2231], [2574, 2595, 2616]]

/-- Quad exit `srli x6,7` (word 279 of the old record body). -/
def quadExitWord : List Nat := [1477, 1872, 2250, 2637]


end TwoPermutationPrototype.QuadOpening
