import CommitGolfCandidate.ReconstructedHonestRecordPriced00
import CommitGolfCandidate.ReconstructedHonestRecordPriced01
import CommitGolfCandidate.ReconstructedHonestRecordPriced02
import CommitGolfCandidate.ReconstructedHonestRecordPriced03
import CommitGolfCandidate.ReconstructedHonestRecordPriced04
import CommitGolfCandidate.ReconstructedHonestRecordPriced05
import CommitGolfCandidate.ReconstructedHonestRecordPriced06
import CommitGolfCandidate.ReconstructedHonestRecordPriced07
import CommitGolfCandidate.ReconstructedHonestRecordIteration

/-!
# Record price from the checked tables

Combines the eight table fragments into a certificate for every checkpoint of
every record, and applies `HonestRecordWalk.sound` from the record entry.  The
result replaces the static 1,190-cycle record price of `HonestRecordCost` by
the record-specific `entry i`.
-/

namespace CommitGolfCandidate.Reconstruction.HonestRecordPrices
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp HonestRecordShapes HonestRecordMemory HonestProtected
open CommitBlocks (addr)

set_option maxRecDepth 32768

private theorem missing (i k : Nat) (outside : k∉points) : current i k=none := by
  unfold current
  split <;> first | rfl | (exfalso; apply outside; decide)

private theorem partition : ∀ k ∈ points, k ∈ ([111,176,272,400,528,656,784,912,1040,1168,1296,1424] : List Nat) ∨ k ∈ ([112,184,288,416,544,672,800,928,1056,1184,1312,1429] : List Nat) ∨ k ∈ ([128,192,304,432,560,688,816,944,1072,1200,1328] : List Nat) ∨ k ∈ ([130,197,320,448,576,704,832,960,1088,1216,1344] : List Nat) ∨ k ∈ ([143,208,336,464,592,720,848,976,1104,1232,1360] : List Nat) ∨ k ∈ ([144,224,352,480,608,736,864,992,1120,1248,1376] : List Nat) ∨ k ∈ ([149,240,368,496,624,752,880,1008,1136,1264,1392] : List Nat) ∨ k ∈ ([160,256,384,512,640,768,896,1024,1152,1280,1408] : List Nat) := by decide

theorem all_priced (i : Fin 128) (k : Nat) : priced i.val k=true := by
  by_cases inside : k∈points
  · rcases partition k inside with h0|h1|h2|h3|h4|h5|h6|h7
    · exact List.all_eq_true.mp (priced00 i) k h0
    · exact List.all_eq_true.mp (priced01 i) k h1
    · exact List.all_eq_true.mp (priced02 i) k h2
    · exact List.all_eq_true.mp (priced03 i) k h3
    · exact List.all_eq_true.mp (priced04 i) k h4
    · exact List.all_eq_true.mp (priced05 i) k h5
    · exact List.all_eq_true.mp (priced06 i) k h6
    · exact List.all_eq_true.mp (priced07 i) k h7
  · simp only [priced,missing i k inside]

theorem cover (i : Fin 128) (pc : Word) (shape : Shape) (at_ : postOf i.val pc=some shape) :
    HonestRecordWalk.walk context Artifact.openingCode stopAt HonestRecordCost.cut (postOf i.val) (table i.val)
      64 pc (shape.model context) (table i.val pc)=true := by
  obtain ⟨j,hj⟩ : ∃ j, HonestBinaryRank.index pc=j := ⟨_,rfl⟩
  have cert := all_priced i j
  unfold postOf at at_
  simp only [hj] at at_
  by_cases aligned : pc=addr j
  · subst aligned
    rw [if_neg (not_not_intro rfl)] at at_
    simp only [priced,at_] at cert
    exact cert
  · rw [if_pos aligned] at at_
    cases at_

/-- One record costs at most its table price plus the continuation at the next
record or the cap entry. -/
theorem record (i : Fin 128) (tail : Nat) (s : MachineState) (pc : s.pc=addr 143) (coins : Bool)
    (ready : Holds context (start i.val) s)
    (boundary : ∀ t : MachineState, HonestCuts.Reaches HonestRecordIteration.image coins HonestRecordCost.cut s t →
      ∀ f r, r ∈ support (execute HonestRecordIteration.image f t coins) → r.cycles ≤ tail)
    (fuel : Nat) (r : Execution) (run : r ∈ support (execute HonestRecordIteration.image fuel s coins)) :
    r.cycles ≤ entry i.val+tail := by
  have first : postOf i.val (addr 143)=some (start i.val) := by
    simp only [postOf]; rfl
  exact HonestRecordWalk.sound context Artifact.openingCode HonestRecordIteration.image
    (Eq.refl (ArtifactEncoding.decode 32 _)) (by decide) stopAt HonestRecordCost.cut (postOf i.val) (table i.val) 64
    (cover i) coins tail fuel 64 (addr 143) _ _ (cover i _ _ first) s pc (models_shape ready)
    (fun q h => by simp only [Shape.model,h,ite_true]) boundary r run

theorem suffix_step (i : Fin 128) : suffix i.val=entry i.val+suffix (i.val+1) := by
  revert i; decide +kernel

theorem suffix_last : suffix 128=0 := by decide +kernel

theorem suffix_zero : suffix 0=147699 := by decide +kernel

end CommitGolfCandidate.Reconstruction.HonestRecordPrices
