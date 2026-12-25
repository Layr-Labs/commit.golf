import CommitGolfCandidate.C20B.Readout
import CommitGolfCandidate.C20B.Writer
import CommitGolfCandidate.C20B.Inputs

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


abbrev fastEnd (fs : Fields) := cursorAt proofBase (fastBits fs)
abbrev slowEnd (b : Nat) (fs : Fields) := cursorAt b (slowBits fs)
abbrev fill (fs : Fields) := (slowBits fs).length%64

structure Room (b : Nat) (fs : Fields) : Prop where
  fits : fastEnd fs ≤ b
  al : b%8=0
  hi : slowEnd b fs + 40 ≤ 68719476736

theorem Room.slow {b : Nat} {fs : Fields} (h : Room b fs) : Window (slowEnd b fs) := by
  have f := h.fits
  have a := h.al
  refine ⟨?_,h.hi,?_⟩
  all_goals unfold fastEnd slowEnd cursorAt proofBase at *;omega

theorem Room.fast {b : Nat} {fs : Fields} (h : Room b fs) : Window (fastEnd fs) := by
  obtain ⟨f,_,l⟩ := h
  unfold Window fastEnd slowEnd cursorAt proofBase at *
  exact ⟨by omega,by omega,by omega⟩

theorem fastEnd_append (xs ys : Fields) :
    fastEnd (xs++ys) = fastEnd xs + 8*widths (· / 64) ys := by
  rw [fastEnd,fastEnd,fast_cursor,fast_cursor,slowBase,slowBase,widths_append];omega

theorem Room.left {b : Nat} {xs ys : Fields} (h : Room b (xs++ys)) : Room b xs := by
  obtain ⟨f,a,l⟩ := h
  rw [fastEnd_append] at f
  refine ⟨by omega,a,?_⟩
  simp only [slowEnd,cursorAt,slowBits,List.flatMap_append,List.length_append] at l ⊢
  omega

theorem StreamsL.move {lag : Nat} {s t : MachineState} {b : Nat} {fs : Fields}
    (h : StreamsL lag s b fs) (room : Room b fs)
    (mem : ∀ x : Word, proofBase ≤ x.toNat → t.mem x = s.mem x)
    (cur : Cursor (fastEnd fs - lag) (slowEnd b fs) (fill fs) t)
    (carry : t.getReg .x24 = s.getReg .x24) : StreamsL lag t b fs := by
  have eq (x : Nat) (lo : proofBase ≤ x) (hi : x < 68719476736) : wordAt t x = wordAt s x := by
    apply mem (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64)]; exact lo
  refine ⟨h.fast.move ?_,h.slow.move ?_,carry.symm ▸ h.carry,cur⟩
  · intro x lo hi
    exact eq _ lo (by have := room.fast.2.1; unfold fastEnd at *;omega)
  · intro x lo hi
    have f := room.fits
    have l := room.hi
    exact eq _ (by unfold fastEnd cursorAt at f;omega) (by unfold slowEnd at l;omega)

/-- The field block writes strictly in the output buffer. -/
theorem Emitted.frame {s t : MachineState} {e₀ a b u y r : Nat}
    (h : Emitted e₀ s t a b u y r) (aw : Window a) (bw : Window b) :
    ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z := by
  intro z hz
  have small : z.toNat < a := hz.trans_le aw.1
  have high : z.toNat < b := hz.trans_le bw.1
  have lim : b < 2^64 := by have := bw.2.1; omega
  have lat : a+24 < 2^64 := by have := aw.2.1; omega
  have e := (h.below high lim).trans (fast_frame s a y _ lat (high.trans lim) (Or.inl small))
  unfold wordAt at e
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at e
  exact e

theorem emit (o : Oracle) {s : MachineState} {b p y r : Nat} {fs : Fields} {val : Digest}
    (pc : At p s) (cov : covers p (field r) = true) (bd : p+21 ≤ 4937)
    (hr : 0 < r) (small : r < 64) (h : Streams s b fs)
    (room : Room b (fs++[(192+r,val)])) (hy : s.getReg .x27 = bv y)
    (al : y%8=0) (sep : y+32 ≤ proofBase) (read : readBuffer s y 32 = val) :
    Reaches o s (fun t => At (p+21) t ∧ Stable s t ∧ Streams t b (fs++[(192+r,val)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.left.fast
  have bw := room.left.slow
  have space : fastEnd fs + 24 ≤ b := by
    have step := room.fits
    rw [fastEnd_append] at step
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at step
    omega
  apply (field_cut o pc cov bd (by omega) small h.cursor hy aw bw
    ⟨by unfold proofBase at sep;omega,al⟩ (sep.trans aw.1)).reaches.imp
  rintro t ⟨pt,e⟩
  refine ⟨pt,e.stable,?_,e.frame aw bw⟩
  rw [← read]
  exact extend_field h rfl hr small space (by have := bw.2.1; unfold slowEnd at *; omega) al e

end C20B
