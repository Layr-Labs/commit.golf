import CommitGolfCandidate.ReconstructedCommitSetup

namespace CommitGolfCandidate.Reconstruction.CommitSchedule
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitControl CommitBlocks CommitLoop CommitSlices CommitSetup

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode

abbrev StateAt (i n : Nat) := At (addr i) (BitVec.ofNat 64 n)

theorem line (a b cycles queries n : Nat) (ord : a ≤ b) (fin : b ≤ 259650)
    (receipt : summarize Artifact.commitCode a b = ⟨true,cycles,queries⟩) :
    Fragment im (b-a) cycles queries (StateAt a n) (StateAt b n) := by
  have h := sound im Artifact.commitCode 0 a b (BitVec.ofNat 64 n) commit_view ord fin
    (show (summarize _ a b).good = true by rw [receipt])
  rw [receipt] at h
  simpa only [Nat.zero_add] using h

theorem lineWord (a b cycles queries : Nat) (c : Word) (ord : a ≤ b) (fin : b ≤ 259650)
    (receipt : summarize Artifact.commitCode a b = ⟨true,cycles,queries⟩) :
    Fragment im (b-a) cycles queries (At (addr a) c) (At (addr b) c) := by
  simpa [StateAt] using line a b cycles queries c.toNat ord fin receipt

def reads (i : Nat) (op : Instr) : Prop :=
  ∀ s : MachineState, s.pc = addr i → fetch im s = some (.base op)

theorem reads_at (i : Fin 259650) (op : Instr)
    (dec : decodeInstruction (Artifact.commitCode.get 32 i) = some (.base op)) : reads i op :=
  fetch_at i _ dec

theorem loop (a b n cycles queries : Nat) (range : n+1 < 2^64) (offset : BitVec 21)
    (body : ∀ c : Word, Fragment im (b-a) cycles queries (At (addr a) c) (At (addr b) c))
    (d : reads b (.ADDI .x20 .x20 4095)) (br : reads (b+1) (.BEQ .x20 .x0 8))
    (back : reads (b+2) (.JAL .x0 offset))
    (target : addr (b+2) + signExtend21 offset = addr a) :
    Fragment im ((n+1)*(b-a+3)-1) ((n+1)*(cycles+3)-1) ((n+1)*queries)
      (StateAt a (n+1)) (StateAt (b+3) 0) := by
  have b1 := addr_next b
  have b2 : addr (b+2) = addr b + 8 := by
    rw [addr_next (b+1),b1,BitVec.add_assoc]; rfl
  have b3 : addr (b+3) = addr b + 12 := by
    rw [addr_next (b+2),b2,BitVec.add_assoc]; rfl
  have hf (c : Word) := branch_zero im (addr (b+1)) c br
  have hb (c : Word) := jump_back im (addr (b+2)) (addr a) c offset back target
  rw [b2] at hb
  have branch (c : Word) : Fragment im 1 1 0 (At (addr b+4) c)
      (At (if c=0 then addr b+12 else addr b+8) c) := by
    have h := hf c
    rw [b1] at h
    simp only [BitVec.add_assoc] at h
    exact h
  have h := counted im (addr a) (addr b) (b-a) cycles queries body
    (fun k => decrement im (addr b) k d) branch hb n range
  have hn := work_eq (b-a) n
  have hc := work_eq cycles n
  rw [show work (b-a) (n+1) = (n+1)*(b-a+3)-1 by omega,
      show work cycles (n+1) = (n+1)*(cycles+3)-1 by omega,← b3] at h
  exact h

/-- Tagged counted loop: entry counter `4*n+tag`, exit counter `tag-4`. -/
theorem loop4 (a b n tag cycles queries : Nat) (htag : tag < 4) (range : 4*n+tag < 2^63) (offset : BitVec 21)
    (body : ∀ c : Word, Fragment im (b-a) cycles queries (At (addr a) c) (At (addr b) c))
    (d : reads b (.ADDI .x20 .x20 4092)) (br : reads (b+1) (.BLT .x20 .x0 8))
    (back : reads (b+2) (.JAL .x0 offset))
    (target : addr (b+2) + signExtend21 offset = addr a) :
    Fragment im ((n+1)*(b-a+3)-1) ((n+1)*(cycles+3)-1) ((n+1)*queries)
      (StateAt a (4*n+tag)) (StateAt (b+3) (18446744073709551612+tag)) := by
  have b1 := addr_next b
  have b2 : addr (b+2) = addr b + 8 := by
    rw [addr_next (b+1),b1,BitVec.add_assoc]; rfl
  have b3 : addr (b+3) = addr b + 12 := by
    rw [addr_next (b+2),b2,BitVec.add_assoc]; rfl
  have hf (c : Word) := branch_neg im (addr (b+1)) c br
  have hb (c : Word) := jump_back im (addr (b+2)) (addr a) c offset back target
  rw [b2] at hb
  have branch (c : Word) : Fragment im 1 1 0 (At (addr b+4) c)
      (At (if BitVec.slt c 0#64 then addr b+12 else addr b+8) c) := by
    have h := hf c
    rw [b1] at h
    simp only [BitVec.add_assoc] at h
    exact h
  have h := counted4 im (addr a) (addr b) (b-a) cycles queries tag htag body
    (fun k => decrement4 im (addr b) k d) branch hb n range
  have hn := work_eq (b-a) n
  have hc := work_eq cycles n
  rw [show work (b-a) (n+1) = (n+1)*(b-a+3)-1 by omega,
      show work cycles (n+1) = (n+1)*(cycles+3)-1 by omega,← b3] at h
  have v : BitVec.ofNat 64 tag + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (18446744073709551612+tag) := by
    rw [BitVec.ofNat_add (18446744073709551612) tag, BitVec.add_comm]
  rw [v] at h
  exact h

/-! Dispatch steps after a shared block. -/

theorem add_counter (i x y : Nat) (r : reads i (.ADDI .x20 .x20 4))
    (h : BitVec.ofNat 64 x + 4#64 = BitVec.ofNat 64 y) :
    Fragment im 1 1 0 (StateAt i x) (StateAt (i+1) y) := by
  apply set_counter i _ _ (.ADDI .x20 .x20 4) r _ rfl
  intro s hs
  refine ⟨rfl,(congrArg (·+4) hs.1).trans (addr_next i).symm,hs.2.1,?_⟩
  change s.getReg .x20 + 4#64 = _
  rw [hs.2.2]; exact h

theorem sub_counter (i x y : Nat) (r : reads i (.ADDI .x20 .x20 4095))
    (h : BitVec.ofNat 64 x + 0xffffffffffffffff#64 = BitVec.ofNat 64 y) :
    Fragment im 1 1 0 (StateAt i x) (StateAt (i+1) y) := by
  apply set_counter i _ _ (.ADDI .x20 .x20 4095) r _ rfl
  intro s hs
  refine ⟨rfl,(congrArg (·+4) hs.1).trans (addr_next i).symm,hs.2.1,?_⟩
  change s.getReg .x20 + 0xffffffffffffffff#64 = _
  rw [hs.2.2]; exact h

theorem beq_taken (i : Nat) (r : reads i (.BEQ .x20 .x0 8)) :
    Fragment im 1 1 0 (StateAt i 0) (StateAt (i+2) 0) := by
  have h := branch_zero im (addr i) (BitVec.ofNat 64 0) r
  have a2 : addr (i+2) = addr i + 8 := by
    rw [addr_next (i+1),addr_next i,BitVec.add_assoc]; rfl
  show Fragment im 1 1 0 (At (addr i) (BitVec.ofNat 64 0)) (At (addr (i+2)) (BitVec.ofNat 64 0))
  rw [a2]
  split at h
  · exact h
  · exact absurd rfl ‹_›

theorem beq_fall (i x : Nat) (nz : BitVec.ofNat 64 x ≠ 0) (r : reads i (.BEQ .x20 .x0 8)) :
    Fragment im 1 1 0 (StateAt i x) (StateAt (i+1) x) := by
  have h := branch_zero im (addr i) (BitVec.ofNat 64 x) r
  show Fragment im 1 1 0 (At (addr i) (BitVec.ofNat 64 x)) (At (addr (i+1)) (BitVec.ofNat 64 x))
  rw [addr_next]
  split at h
  · exact absurd ‹_› nz
  · exact h

theorem jump_to (i j : Nat) (c : Word) (offset : BitVec 21) (r : reads i (.JAL .x0 offset))
    (target : addr i + signExtend21 offset = addr j) :
    Fragment im 1 1 0 (At (addr i) c) (At (addr j) c) :=
  jump_back im (addr i) (addr j) c offset r target

end CommitGolfCandidate.Reconstruction.CommitSchedule
