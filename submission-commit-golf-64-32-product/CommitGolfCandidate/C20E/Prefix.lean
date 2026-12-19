import CommitGolfCandidate.C20E.MarkStep
import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks high startScan)
set_option maxHeartbeats 3000000

theorem mark_run (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card)
    (j : Nat) (le : j ≤ x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ Marking x j t := by
  induction j with
  | zero => exact mark_begin o x pos
  | succ j ih =>
    obtain ⟨s,r,h⟩ := ih (by omega)
    obtain ⟨t,a,b⟩ := mark_step o h le
    exact ⟨t,r.trans a,b⟩

theorem mark_scan (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ At 4376 t ∧
      ScanState x.positions.card x.proof.length (sortedGroups x.positions)
        (frontier x.positions) t ∧ high (checkStart x) t := by
  have lim := card_bound x.positions
  obtain ⟨s,r,h⟩ := mark_run o x pos x.positions.card le_rfl
  have a : At 36 s := by simpa using h.pc
  have len : (ordered x.positions).length = x.positions.card := by simp [ordered]
  have marks : Marks s (sortedGroups x.positions) := by
    have g := h.marks
    rw [firstGroups, List.take_of_length_le len.le] at g;exact g
  have load : C19B.Op.Loaded s x.positions.card := by
    intro j hj
    change (s.getMem (bv (ix j))).toNat < _
    rw [ix_high h.mem j hj]
    have bound : ((ordered x.positions)[j]'(by omega)).val.val < 16777216 :=
      ((ordered x.positions)[j]'(by omega)).val.isLt
    rw [bv_toNat (by omega)];exact bound
  have ok : linearOK s startScan := by sym [startScan]
  obtain ⟨r',a'⟩ := straight (o := o) a (show covers 36 startScan = true by decide +kernel) ok
  have st : ScanState x.positions.card x.proof.length (sortedGroups x.positions) [] (seq s startScan) :=
    ⟨⟨⟨⟨rfl,h.x15,h.x16,h.x18,load⟩,marks,rfl,rfl,rfl,rfl⟩,trivial⟩,
      h.x8,h.x9,h.x14,h.x17,h.empty⟩
  obtain ⟨t,rt,at',sc,mem⟩ := scan_frontier o a' lim st (root_set x.positions pos)
  exact ⟨t,(r.trans r').trans rt,at',sc,C20B.high_trans h.mem (show high s t from mem)⟩

theorem upper_words {s t : MachineState} (h : high s t) (a : Nat)
    (lo : 16384 ≤ a) (hi : a < W64) : t.getMem (bv a) = s.getMem (bv a) :=
  h _ (by rw [bv_toNat hi];exact lo)

theorem incoming_init (o : Oracle) (m : Message) (p : Positions) (z : CompleteSaltTape120)
    {s : MachineState} (h : high (checkStart (C18Machine.honestCheckInput o m p z)) s) :
    Incoming m s 0 (ordered p) := by
  let x := C18Machine.honestCheckInput o m p z
  have card := card_bound p
  have len : (ordered p).length = p.card := by simp [ordered]
  constructor
  · intro k hk
    rw [Nat.zero_add]
    exact ix_high (x := x) h k (by change k < p.card;omega)
  · intro k hk u hu
    rw [Nat.zero_add,upper_words h _ (by unfold valptr;omega) (by unfold valptr;omega)]
    exact val_word x k (i := (ordered p)[k]) (List.getElem?_eq_getElem hk) u hu

end C20E
