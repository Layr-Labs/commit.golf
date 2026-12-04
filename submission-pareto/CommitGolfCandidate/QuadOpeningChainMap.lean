import CommitGolfCandidate.QuadOpeningImage

/-! # Word positions inside the four record chains

Each record runs, after its path select, through the chain of its alignment class `b`
(`recordBase % 8 = 2b`). These tables give, per class, where each piece of the record code sits. -/

namespace TwoPermutationPrototype.QuadOpening

def at4 (xs : List Nat) (b : Nat) : Nat := xs.getD b 0

def at43 (xs : List (List Nat)) (b j : Nat) : Nat := (xs.getD b []).getD j 0

/-- Nonce setup `ld x6; slli; add` (word 43 of the old record body). -/
def nonceWord : List Nat := [1447, 2573, 2175, 1755]

/-- Leaf group `srli; mul; add; slli` (word 63 of the old record body); the nonce body falls through
to it. -/
def leafGroupWord : List Nat := [1454, 2587, 2186, 1768]

/-- Leaf mate heads (words 67+36j of the old record body). -/
def leafHeadWords : List (List Nat) := [[1458, 1469, 1480], [2591, 2615, 2639], [2190, 2209, 2228], [1772, 1793, 1814]]

/-- Leaf-to-quad entry `add x6,x19; srli 7` (word 175 of the old record body). -/
def leafEntryWord : List Nat := [1491, 2663, 2247, 1835]

/-- Quad group (word 177 of the old record body). -/
def quadGroupWord : List Nat := [1493, 2665, 2249, 1837]

/-- Quad mate heads (words 181+36j of the old record body). -/
def quadHeadWords : List (List Nat) := [[1497, 1508, 1519], [2669, 2693, 2717], [2253, 2272, 2291], [1841, 1862, 1883]]

/-- Quad exit `srli x6,7` (word 289 of the old record body). -/
def quadExitWord : List Nat := [1530, 2741, 2310, 1904]

/-- Quad2 group (word 290 of the old record body). -/
def quad2GroupWord : List Nat := [1531, 2742, 2311, 1905]

/-- Quad2 mate heads (words 294+36j of the old record body). -/
def quad2HeadWords : List (List Nat) := [[1535, 1546, 1557], [2746, 2770, 2794], [2315, 2334, 2353], [1909, 1930, 1951]]

/-- Quad2 exit `srli x6,7` (word 402 of the old record body). -/
def quad2ExitWord : List Nat := [1568, 2818, 2372, 1972]


end TwoPermutationPrototype.QuadOpening
