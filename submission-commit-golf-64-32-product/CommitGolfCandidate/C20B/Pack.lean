import CommitGolfCandidate.C20B.PackOut
import CommitGolfCandidate.C20B.Collect

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32768

/-- The eight ALU instructions at 3210 reorganize the four zero-padded registers. -/
theorem assembled_bits {s : MachineState} {xs ys zs ws : List Bool}
    (x : WordBits (s.getReg .x1) xs) (y : WordBits (s.getReg .x2) ys)
    (z : WordBits (s.getReg .x6) zs) (w : WordBits (s.getReg .x27) ws)
    (lx : xs.length = 48) (ly : ys.length = 48) (lz : zs.length = 48) (lw : ws.length = 48) :
    let t := seq s C19B.Op.assemble
    xs ++ ys ++ zs ++ ws = wholeBits (t.getReg .x1) ++ wholeBits (t.getReg .x2) ++ wholeBits (t.getReg .x6) :=
  by
    simp (disch := decide) only [seq,C19B.Op.assemble,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne]
    exact regroup4 x y z w lx ly lz lw

theorem finish_pack (o : Oracle) {s : MachineState} {b : Nat} {fs gs : Fields}
    (pc : At 3210 s) (h : Pending 176 s b fs gs) (bytes : s.getReg .x11 = 64)
    (room : Room b gs) (old : Room b fs)
    (bits : let n := seq s C19B.Op.assemble
            slowBits gs = slowBits fs ++ wholeBits (n.getReg .x1) ++ wholeBits (n.getReg .x2) ++ wholeBits (n.getReg .x6)) :
    Reaches o s (fun t => At 3246 t ∧ Keep s t ∧ (∀ x : Word, x.toNat < proofBase → t.mem x = s.mem x) ∧
      StreamsL 176 t b gs) := by
  refine (fixedStraight pc assemble_code (assemble_ok s)).reaches.bind ?_
  rintro _ ⟨pn,rfl⟩
  let n := seq s C19B.Op.assemble
  have c := h.cursor
  have cn : Cursor (fastEnd gs-176) (slowEnd b fs) (fill fs) n := ⟨c.fast,c.slow,c.used⟩
  have empty (hu : fill fs = 0) : n.getReg .x24 = 0 := by
    change s.getReg .x24 = 0
    apply BitVec.eq_of_getLsbD_eq;intro j hj
    have e : remainder (slowBits fs) = [] := List.eq_nil_of_length_eq_zero ((remainder_size _).trans hu)
    rw [h.carry j hj,e];simp
  refine (packed_cut o (s := n) pn cn bytes old.slow (Nat.mod_lt _ (by decide)) empty).reaches.bind ?_
  rintro t ⟨pt,st,ct,mem,last⟩
  obtain ⟨wr,carry,keep⟩ := three_values (s := n) old.slow h.slow h.carry mem last
  apply (fixedStraight pt advance3_code (advance3_ok t)).reaches.imp
  rintro _ ⟨pq,rfl⟩
  have ks : Stable s n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have kt : Stable t (seq t advance3) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have lo := old.slow.1
  have fits : fastEnd gs ≤ slowEnd b fs := room.fits.trans (Nat.le_add_right _ _)
  have len : (slowBits gs).length = (slowBits fs).length + 192 := by
    rw [bits];simp only [List.length_append,whole_length] <;> omega
  have next : slowEnd b gs = slowEnd b fs + 24 := by unfold slowEnd cursorAt;rw [len];omega
  have same : fill gs = fill fs := by unfold fill;rw [len] <;> omega
  refine ⟨pq,(ks.trans (st.trans kt)).keepR,fun x hx => keep x (lt_of_lt_of_le hx lo),?_,?_,?_,?_⟩
  · apply h.fast.move
    intro x _ hi
    have lt : x < slowEnd b fs := lt_of_lt_of_le hi fits
    apply keep (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := old.slow.2.1;omega)];exact lt
  · rw [bits]; exact wr
  · rw [bits]; exact carry
  · change Cursor (fastEnd gs-176) (slowEnd b gs) (fill gs) _
    rw [next,same]
    refine ⟨ct.fast,?_,ct.used⟩
    exact (congrArg (· + signExtend12 24) ct.slow).trans (BitVec.ofNat_add_ofNat _ 24)

theorem root_size (o : Oracle) (td : TD) (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    (restPart (sibling td o i h).1 (sibling td o i h).2).length = 48 := by
  rw [sibling_root td o i lo hi]
  simp only [reference_remainder _ 48 (by decide),List.length_map,List.length_range]

theorem root_end (o : Oracle) (td : TD) (i : Index) (gs : Fields) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    fastEnd (gs++[sibling td o i h]) = fastEnd gs + 24 := by
  rw [fastEnd_append,sibling_root td o i lo hi];norm_num [widths]

end C20B
