import CommitGolfCandidate.F64BReadSet
import CommitGolfCandidate.F64BLow
import CommitGolfCandidate.InputMemory

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling
set_option maxHeartbeats 1200000
attribute [local irreducible] readBuffer

theorem selectedBound (ps : Positions) {h j : Nat} (sel : selected ps h j) : j<2^(24-h) := by
  obtain ⟨lo,hi,i,_,eq⟩:=sel
  have bound : i.val<16777216 := i.isLt
  interval_cases h <;> norm_num at eq ⊢ <;> omega

private theorem keptUpper {ps pre post} {par : Nat → BitVec 256 → BitVec 256 → BitVec 256}
    {g} (b : Rebuilt g par ps pre post) (a : Nat) (small : a < tdBase+32*2^19) :
    post.getByte (BitVec.ofNat 64 a) = pre.getByte (BitVec.ofNat 64 a) := by
  apply b.frame a (by unfold tdBase at small;omega)
  intro h j sel
  obtain ⟨lo,hi,_⟩:=sel
  left
  interval_cases h <;> norm_num [tdBase,LENGTH,LOG_LENGTH] at small ⊢ <;> omega

private theorem windowFrame {a width : Nat} {s t : MachineState}
    (same : ∀ k<width, t.getByte (BitVec.ofNat 64 (a+k)) = s.getByte (BitVec.ofNat 64 (a+k))) :
    readBuffer t a width = readBuffer s a width := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [same i (Finset.mem_range.mp hi)]

theorem repairedNodes {o m salts ps pre post}
    (stored : Stored referenceB o m salts (readBuffer pre tdBase tdBytes))
    (fixed : Rebuilt .B (parent .B o.compression) ps pre post)
    (n : Nat) (want : BReader.readable ps n) :
    readBuffer post (tdBase+32*n) 32=heap referenceB o m salts n := by
  rcases want with ⟨lo,hi⟩|⟨h,j,sel,rfl⟩
  · rw [windowFrame (s:=pre) (fun i h => keptUpper fixed _ (by omega))]
    have cap : 32*n+32≤tdBytes := by unfold tdBytes;omega
    exact (read_buffer_slice pre tdBase tdBytes (32*n) 32 cap).symm.trans (stored.nodes n lo hi)
  · rw [fixed.nodes h j sel,lowNodes stored h j (Nat.le_trans sel.2.1 (by decide)) (selectedBound ps sel)]
    have e : LENGTH/2^h=2^(24-h) := by
      obtain ⟨lo,hi,_⟩:=sel
      interval_cases h <;> decide
    rw [e]

theorem repairedReplies {o m salts ps pre post}
    (stored : Stored referenceB o m salts (readBuffer pre tdBase tdBytes))
    (fixed : Rebuilt .B (parent .B o.compression) ps pre post) (i : Index) :
    readBuffer post (tdBase+(replyOffset+200*i.val)) 200 = reply o m salts i := by
  have bound : i.val < 16777216 := i.isLt
  have cap : replyOffset+200*i.val+200≤tdBytes := by unfold replyOffset tdBytes;omega
  rw [windowFrame (s:=pre) ?_]
  · exact (read_buffer_slice pre tdBase tdBytes _ _ cap).symm.trans (stored.replies i)
  · intro k hk
    apply fixed.frame _ (by unfold tdBase replyOffset;omega)
    intro h j sel
    have small:=selectedBound ps sel
    obtain ⟨lo,hi,_⟩:=sel
    right
    interval_cases h <;> norm_num [tdBase,LENGTH,LOG_LENGTH,replyOffset] at small ⊢ <;> omega

end CommitGolfCandidate.F64
