import CommitGolf.Artifact
import CommitGolf.Statements

/-! Integer ledger lemmas. Parameters are counts, not executions. The caller must supply
a refinement showing that each machine run has the specified counts. -/
namespace CommitGolf.C18
open CommitGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
attribute [local irreducible] ArtifactEncoding.decode

theorem admission : Artifact.submission.Admission := by
  intro p
  cases p <;> simp only [Artifact.submission,Image.Valid,Image.byteSize,LayoutValid,
    dataBase,ArtifactEncoding.length_decode] <;> decide

def commitSteps : Nat := 321747654

theorem commit_ledger : commitSteps = 321747654 ∧ commitSteps ≤ 2^31 ∧
    commitSteps + 7*50542591 + 29*16777216 + 4*8388608 = 1195639487 := by decide

def tailBits (k f l : Nat) := 575*k + 46*f - 8*l
def wire (k f l : Nat) := 392*k + 24*f + (tailBits k f l + 7)/8
-- Per index: 15 first rows, 8 internal rows, roots 2 through 4, one cached merge, height seven and one inverse.
-- A record spill costs three steps (the shift is an immediate); a frontier spill costs five.
def openSteps (k f l : Nat) :=
  1320 + 286*k + 20*f + 4*(f-l) + 2*(575*k/64) + 5*(tailBits k f l/64 - 575*k/64)
def openCycles (k f l : Nat) := openSteps k f l + 7*(28*k) + 28*k + 3*(1+3*k)
def checkSteps (k f l u a : Nat) :=
  14415 + 763*k + 3*(k-u) + 24*f + l + 6*(tailBits k f l/64) + 8*a

-- u, r, s are occupied groups at heights 15, 16, 17. t counts occupied nodes at 18..23.
-- Missing children at heights 15..16 (node >= 256) number l, and total missing children number f.
-- The upper six levels contain at most 64+32+16+8+4+2 = 126 nodes.
structure Counts (k f l u r s t : Nat) : Prop where
  sr : s ≤ r
  ru : r ≤ u
  ku : u ≤ k
  t18 : t ≤ s + 62
  t126 : t ≤ 126
  child : l + u = r + 2*s
  total : f + u = 2 + r + s + t
  subset : l ≤ f

theorem frontier_bounds {k f l u r s t : Nat} (c : Counts k f l u r s t) :
    f ≤ 256 ∧ l ≤ f ∧ 238*f - 8*l ≤ 58880 := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := c
  omega

theorem batch_bound {f l u r s t : Nat} (c : Counts BATCH f l u r s t) :
    wire BATCH f l ≤ 66736 ∧ openCycles BATCH f l ≤ 75935 := by
  obtain ⟨hf,hl,hw⟩ := frontier_bounds c
  obtain ⟨_,_,_,_,_,_,_,_⟩ := c
  unfold wire openCycles openSteps tailBits BATCH
  omega

theorem attainable_counts :
    Counts 128 256 256 128 128 128 126 ∧
    wire 128 256 256 = 66736 ∧ openCycles 128 256 256 ≤ 75935 := by
  refine ⟨?_,by decide,by decide⟩
  constructor <;> decide

theorem commit_calls : 50542591 + 16777216 ≤ COMMIT_BUDGET := by decide
theorem public_calls (k a : Nat) (hk : k ≤ LENGTH) (ha : a ≤ 8*k) :
    29*k + k ≤ OPEN_BUDGET k ∧ 91*k + k + a ≤ CHECK_BUDGET k ∧
      91*k + k + a ≤ 2^31 := by
  change k ≤ 16777216 at hk
  unfold OPEN_BUDGET CHECK_BUDGET
  omega

theorem sufficient_space_fuel {k f l u r s t a : Nat} (c : Counts k f l u r s t)
    (hk : k ≤ LENGTH) (ha : a ≤ 511) :
    wire k f l + 16 ≤ 2^33 ∧ openSteps k f l ≤ 2^40 ∧ checkSteps k f l u a ≤ 2^40 := by
  change k ≤ 16777216 at hk
  obtain ⟨hf,hl,_⟩ := frontier_bounds c
  unfold wire openSteps checkSteps tailBits
  omega
end CommitGolf.C18
