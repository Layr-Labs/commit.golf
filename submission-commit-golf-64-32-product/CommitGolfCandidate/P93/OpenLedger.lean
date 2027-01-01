/-! P93 opening ledger (worker OPEN). Integer facts only: the caller supplies, from the machine proofs,
that an opening run of `k` positions costs at most `openBound93 k n256 n238 n230 m16` cycles and reports
`wire93 k n256 n238 n230` bytes, where the frontier of the 6/5/5 cap (`capFrontier655`) has `n256` nodes of
256 bits (U_k / T_j), `n238` height-17 nodes and `n230` nodes at heights 15/16, and `m16` height-16 nodes are marked.

Cycle split of the P93 opening image (exact on every simulated set, see swarm/open.md):
* prefix (w0..w21 mark loop, jal at w22): `9 + 7k`
* generator G (w4937..w8828): `1102 + 4 n256 + 3 n238 + 4 n230 + 3 m16`
* length tail + loop setup (w4388..w4410): `23`
* records (w2939..w3427): `867k + 1 + 5 ⌊572k/64⌋`
* frontier writer (w4863..w4932, finish w4914..w4918): at most
  `11 + 17 n256 + 21 n238 + 19 n230 + 5 ⌊(572k mod 64 + 46 n238 + 38 n230)/64⌋`. -/
namespace P93.Open
set_option autoImplicit false

def recordBits93 : Nat := 572

/-- Section-B bits of a k-position proof. -/
def tailBits93 (k n238 n230 : Nat) : Nat := 572*k + 46*n238 + 38*n230

/-- Proof bytes: section A (49 words per record, 3 words per frontier node and one more per 256-bit node)
and the rounded-up section B. -/
def wire93 (k n256 n238 n230 : Nat) : Nat :=
  392*k + 24*(n256+n238+n230) + 8*n256 + (tailBits93 k n238 n230 + 7)/8

def prefixCycles (k : Nat) : Nat := 9 + 7*k
def genCycles (n256 n238 n230 m16 : Nat) : Nat := 1102 + 4*n256 + 3*n238 + 4*n230 + 3*m16
def setupCycles : Nat := 23
def recordCycles (k : Nat) : Nat := 866*k + 1 + 5*(572*k/64)
def writerCycles (k n256 n238 n230 : Nat) : Nat :=
  11 + 17*n256 + 21*n238 + 19*n230 + 5*((572*k%64 + 46*n238 + 38*n230)/64)

/-- The opening-cycle bound as one closed form. -/
def openBound93 (k n256 n238 n230 m16 : Nat) : Nat :=
  1146 + 873*k + 21*n256 + 24*n238 + 23*n230 + 3*m16 + 5*(tailBits93 k n238 n230/64)

theorem split93 (k n256 n238 n230 m16 : Nat) :
    prefixCycles k + genCycles n256 n238 n230 m16 + setupCycles + recordCycles k +
      writerCycles k n256 n238 n230 = openBound93 k n256 n238 n230 m16 := by
  unfold prefixCycles genCycles setupCycles recordCycles writerCycles openBound93 tailBits93
  omega

/-- Counting facts about the marked cap tree of one opening (`k` positions, `h` marked height-15 nodes,
`m16` marked height-16 nodes, `a` marked height-17 nodes, `tm` marked T nodes whose child counts sum to `nT`,
`um` marked U nodes whose child counts sum to `sU`). T_21 has 2 children and U_4 has 2, all others 6 and 5. -/
def Counts93 (k n256 n238 n230 m16 : Nat) : Prop :=
  ∃ h a nT tm um sU : Nat,
    h ≤ k ∧ m16 ≤ h ∧ h ≤ 2*m16 ∧ a ≤ m16 ∧ m16 ≤ 2*a ∧ a ≤ nT ∧ nT ≤ 128 ∧ tm ≤ a ∧ tm ≤ 22 ∧
    nT + 6*(22-tm) ≤ 132 ∧ um ≤ tm ∧ tm ≤ sU ∧ sU ≤ 22 ∧ um ≤ 5 ∧ sU + 5*(5-um) ≤ 25 ∧ 1 ≤ um ∧
    n256 = (sU - tm) + (5 - um) ∧ n238 = nT - a ∧ n230 = 2*a + m16 - h

theorem frontier_bits93 {k n256 n238 n230 m16 : Nat} (c : Counts93 k n256 n238 n230 m16) :
    256*n256 + 238*n238 + 230*n230 ≤ 58880 := by
  obtain ⟨h,a,nT,tm,um,sU,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e1,e2,e3⟩ := c
  subst e1 e2 e3
  omega

theorem batch_bound93 {n256 n238 n230 m16 : Nat} (c : Counts93 128 n256 n238 n230 m16) :
    wire93 128 n256 n238 n230 ≤ 66688 ∧ openBound93 128 n256 n238 n230 m16 ≤ 125642 := by
  have bits := frontier_bits93 c
  obtain ⟨h,a,nT,tm,um,sU,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e1,e2,e3⟩ := c
  subst e1 e2 e3
  unfold wire93 openBound93 tailBits93
  constructor <;> omega

/-- The spread opening (one position in each height-17 node) attains both bounds. -/
theorem attained93 :
    Counts93 128 0 0 256 128 ∧ wire93 128 0 0 256 = 66688 ∧ openBound93 128 0 0 256 128 = 125642 :=
  ⟨⟨128,128,128,22,5,22,by decide⟩,by decide,by decide⟩

end P93.Open
