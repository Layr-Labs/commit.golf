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

def commitSteps : Nat :=
  42 + 4096 * (2 + 6*4096 + 3 + 2*4096 + 5 + 10*4096 + 3 + 64*200 + 5) - 1 +
  (10*8 + 8*11) + 7*(131072+65536+255) +
  15*32768 + 18*16384 + 21*8192 + 24*7936 + 11

theorem commit_ledger : commitSteps = 357019605 ∧ commitSteps ≤ 2^31 ∧
    commitSteps + 7*50631935 + 29*16777216 + 2*16777216 = 1231536846 := by decide

def tailBits (k f l : Nat) := 610*k + 46*f - 7*l
def wire (k f l : Nat) := 416*k + 24*f + (tailBits k f l + 7)/8
def openSteps (k f l : Nat) := 4374 + 731*k + 24*f + l + 5*(tailBits k f l/64)
def openCycles (k f l : Nat) := openSteps k f l + 7*(62*k) + 29*k + 3*(5+3*k)
def checkSteps (k f l u a : Nat) :=
  5410 + 741*k + 3*(k-u) + 24*f + l + 6*(tailBits k f l/64) + 8*a

-- u, r are occupied groups at heights 16,17. t counts occupied nodes at 18..23.
-- Missing children at height 16 number l, and total missing children number f.
-- The upper six levels contain at most 64+32+16+8+4+2 nodes.
structure Counts (k f l u r t : Nat) : Prop where
  ur : r ≤ u
  ku : u ≤ k
  t18 : t ≤ r + 62
  t126 : t ≤ 126
  child : l + u = 2*r
  total : f + u = 2 + r + t
  subset : l ≤ f

theorem frontier_bounds {k f l u r t : Nat} (c : Counts k f l u r t) :
    f ≤ 128 ∧ l ≤ f ∧ 238*f - 7*l ≤ 30016 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := c
  omega

theorem batch_bound {f l u r t : Nat} (c : Counts BATCH f l u r t) :
    wire BATCH f l ≤ 66760 ∧ openCycles BATCH f l ≤ 168063 := by
  obtain ⟨hf,hl,hw⟩ := frontier_bounds c
  unfold wire openCycles openSteps tailBits BATCH
  omega

theorem attainable_counts :
    Counts 128 128 64 64 64 126 ∧ Counts 128 128 128 128 128 126 ∧
    wire 128 128 64 = 66760 ∧ openCycles 128 128 128 = 168063 := by
  refine ⟨?_,?_,by decide,by decide⟩ <;> constructor <;> decide

theorem commit_calls : 50631935 + 16777216 ≤ COMMIT_BUDGET := by decide
theorem public_calls (k a : Nat) (hk : k ≤ LENGTH) (ha : a ≤ 8*k) :
    62*k + k ≤ OPEN_BUDGET k ∧ 88*k + k + a ≤ CHECK_BUDGET k ∧
      88*k + k + a ≤ 2^31 := by
  change k ≤ 16777216 at hk
  unfold OPEN_BUDGET CHECK_BUDGET
  omega

theorem sufficient_space_fuel {k f l u r t a : Nat} (c : Counts k f l u r t)
    (hk : k ≤ LENGTH) (ha : a ≤ 255) :
    wire k f l + 16 ≤ 2^33 ∧ openSteps k f l ≤ 2^40 ∧ checkSteps k f l u a ≤ 2^40 := by
  change k ≤ 16777216 at hk
  obtain ⟨hf,hl,_⟩ := frontier_bounds c
  unfold wire openSteps checkSteps tailBits
  omega
end CommitGolf.C18
