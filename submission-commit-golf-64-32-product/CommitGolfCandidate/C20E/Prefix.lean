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

private theorem start_jal_eq (s : MachineState) (k : BitVec 21) :
    execInstrBr s (.JAL .x0 k) = s.setPC (s.pc + signExtend21 k) := rfl

private theorem start_setPC_mem (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

private theorem start_setPC_shadow_mem (s : MachineState) (w : Word) :
    (shadow (s.setPC w)).mem = (shadow s).mem := rfl

theorem mark_scan (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ At 4376 t ∧
      ScanState x.positions.card x.proof.length (sortedGroups x.positions)
        (frontier x.positions) t ∧ high (checkStart x) t := by
  have lim := card_bound x.positions
  obtain ⟨s,r,h⟩ := mark_run o x pos x.positions.card le_rfl
  have a : At 38 s := by simpa using h.pc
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
  obtain ⟨r',a'⟩ := straight (o := o) a (show covers 38 startScan = true by decide +kernel) ok
  let u := execInstrBr (seq s startScan) (.JAL .x0 21188)
  have ru : Reach o (seq s startScan) u [] :=
    one_step (o := o) (show At 42 (seq s startScan) from a')
      (show instr 42 = some (.JAL .x0 21188) by decide +kernel)
      (fun h => by cases h)
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have u_eq : u = (seq s startScan).setPC ((seq s startScan).pc + signExtend21 21188) :=
    start_jal_eq _ _
  have au : At 5339 u := by
    rw [u_eq]
    have spc : At 42 (seq s startScan) := a'
    unfold At C19B.At at spc ⊢
    change ((seq s startScan).pc + signExtend21 21188).toNat = 4096 + 4 * 5339
    have hse : signExtend21 21188 = bv (4 * (5339 - 42)) := by decide
    rw [hse, BitVec.toNat_add, spc, bv_toNat (by omega), two64]
  have st : ScanState x.positions.card x.proof.length (sortedGroups x.positions) [] u := by
    rw [u_eq]
    have hreg : ∀ q, ((seq s startScan).setPC ((seq s startScan).pc + signExtend21 21188)).getReg q =
        (seq s startScan).getReg q := fun q => MachineState.getReg_setPC ..
    have hmem : ((seq s startScan).setPC ((seq s startScan).pc + signExtend21 21188)).mem = s.mem :=
      start_setPC_mem _ _
    have hsh : (shadow ((seq s startScan).setPC ((seq s startScan).pc + signExtend21 21188))).mem = s.mem :=
      start_setPC_shadow_mem _ _
    have hshr : ∀ q, (shadow ((seq s startScan).setPC ((seq s startScan).pc + signExtend21 21188))).getReg q =
        (shadow (seq s startScan)).getReg q :=
      fun q => by simp [shadow, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    exact ⟨⟨⟨⟨by rw [hshr]; rfl,
      by rw [hshr]; exact h.x15,
      by rw [hshr]; exact h.x16,
      by rw [hshr]; exact h.x18,
      fun j hj => by
        have := load j hj
        simpa only [C19B.Op.Loaded, MachineState.getMem, hsh] using this⟩,
      fun d n hd _ b' => by
        have := marks d n hd b'
        simpa only [C19B.Op.flag, C19B.mb, MachineState.getByte, MachineState.getMem, hsh] using this,
      by rw [hshr]; rfl,
      by rw [hshr]; rfl,
      by rw [hshr]; rfl,
      by rw [hshr]; rfl⟩, trivial⟩,
      by rw [hreg]; exact h.x8, by rw [hreg]; exact h.x9,
      by rw [hreg]; exact h.x14, by rw [hreg]; exact h.x17,
      fun n hn => by
        have := h.empty n hn
        simpa only [MachineState.getByte, MachineState.getMem, hmem] using this,
      fun d n hd b' => by
        have := marks d n hd b'
        simpa only [C19B.Op.flag, C19B.mb, MachineState.getByte, MachineState.getMem, hsh] using this⟩
  obtain ⟨t,rt,at',sc,mem⟩ := scan_frontier o au lim st (root_set x.positions pos)
  exact ⟨t,((r.trans r').trans ru).trans rt,at',sc,
    C20B.high_trans h.mem (C20B.high_trans (fun a _ => by rw [u_eq]; exact congrFun (start_setPC_mem _ _) a) mem)⟩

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
