import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 33 of the old record body). -/
def nonceWord : List Nat := [1393, 1717, 2142, 2529]

/-- Nonce advance `addi x21,16` (word 52 of the old record body). -/
def nonceAdvanceWord : List Nat := [1400, 1731, 2153, 2542]

/-- Leaf group `srli; mul; add; slli` (word 53 of the old record body). -/
def leafGroupWord : List Nat := [1401, 1732, 2154, 2543]

/-- Leaf mate heads (words 57+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1405, 1417, 1429], [1736, 1761, 1786], [2158, 2178, 2198], [2547, 2569, 2591]]

/-- Leaf mate tails (words 92+36j of the old record body). -/
def leafTailWords : List (List Nat) := [[1416, 1428, 1440], [1760, 1785, 1810], [2177, 2197, 2217], [2568, 2590, 2612]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 165 of the old record body). -/
def leafEntryWord : List Nat := [1441, 1811, 2218, 2613]

/-- Quad group (word 167 of the old record body). -/
def quadGroupWord : List Nat := [1443, 1813, 2220, 2615]

/-- Quad mate heads (words 171+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1447, 1459, 1471], [1817, 1842, 1867], [2224, 2244, 2264], [2619, 2641, 2663]]

/-- Quad mate tails (words 206+36j of the old record body). -/
def quadTailWords : List (List Nat) := [[1458, 1470, 1482], [1841, 1866, 1891], [2243, 2263, 2283], [2640, 2662, 2684]]

/-- Quad exit `srli x6,7` (word 279 of the old record body). -/
def quadExitWord : List Nat := [1483, 1892, 2284, 2685]


end TwoPermutationPrototype.QuadOpening
