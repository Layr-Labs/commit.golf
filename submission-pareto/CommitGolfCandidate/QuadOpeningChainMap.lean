import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 33 of the old record body). -/
def nonceWord : List Nat := [1394, 1702, 2111, 2482]

/-- Leaf group `srli; mul; add; slli` (word 53 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1401, 1716, 2122, 2495]

/-- Leaf mate heads (words 57+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1405, 1416, 1427], [1720, 1744, 1768], [2126, 2145, 2164], [2499, 2520, 2541]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 165 of the old record body). -/
def leafEntryWord : List Nat := [1438, 1792, 2183, 2562]

/-- Quad group (word 167 of the old record body). -/
def quadGroupWord : List Nat := [1440, 1794, 2185, 2564]

/-- Quad mate heads (words 171+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1444, 1455, 1466], [1798, 1822, 1846], [2189, 2208, 2227], [2568, 2589, 2610]]

/-- Quad exit `srli x6,7` (word 279 of the old record body). -/
def quadExitWord : List Nat := [1477, 1870, 2246, 2631]


end TwoPermutationPrototype.QuadOpening
