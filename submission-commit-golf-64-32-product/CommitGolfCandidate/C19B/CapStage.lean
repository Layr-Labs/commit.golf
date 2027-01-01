import CommitGolfCandidate.C19B.Edges

/-! P93 permutation cap stage (check words 5309..7095): 22 T nodes (flags 1056+j), 5 U nodes
(flags 1040+k), unconditional root, then the root comparison. Every T/U node is guarded by its
mark byte and makes one call iff its mark is set; the root call is paid by the constant node-1
unit of `cnt`. The protected array [1024,1536) is never written in this stage, so the marks
seen by each guard are the marks present on entry (`LowFrame`). -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def noByteAt (p : Nat) : Bool :=
  match instr p with
  | some (.SB _ _ _) => false
  | _ => true

def noBytes (p : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => noByteAt p && noBytes (p + 1) k

theorem noBytes_spec (p len : Nat) (h : noBytes p len = true) :
    ∀ q, p ≤ q → q < p + len → ∀ a v off, instr q ≠ some (.SB a v off) := by
  induction len generalizing p with
  | zero => intro q h1 h2; omega
  | succ k ih =>
    simp only [noBytes, Bool.and_eq_true] at h
    intro q h1 h2 a v off e
    by_cases hq : q = p
    · subst hq; simp [noByteAt, e] at h
    · exact ih (p + 1) h.2 q (by omega) (by omega) a v off e

theorem ltransfer {b : Block} {p : Nat} {s n : MachineState} {i : Instr} {fee : Nat}
    (hp : At p s) (small : p < 15367) (hs : Holds (b.pre p) s) (ok : row b p = true)
    (hi : instr p = some i) (step : Move s i n fee) (nb : ∀ a v off, i ≠ .SB a v off) :
    ∃ (q : Nat × AState) (d : Nat), edge b p d q = true ∧ At q.1 n ∧
      Holds q.2 n ∧ Keeps b s n ∧ LowFrame s n ∧ fee ≤ d := by
  have low : 4096 + 4 * p + 4 < 18446744073709551616 := by omega
  simp only [row, hi] at ok
  cases step with
  | pub arg answer tag query =>
    simp only [isCall, ↓reduceIte, Bool.and_eq_true] at ok
    obtain ⟨pc, h, regs', fr⟩ := ecall_sound hp low hs ok.1 arg answer
    exact ⟨_, 1, ok.2, pc, h, fun r _ => regs' r, fr, le_rfl⟩
  | @ord i n st =>
    split at ok
    · rename_i e
      cases tagCall e
      contradiction
    split at ok
    · rename_i u hu
      simp only [validEff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
      obtain ⟨q, mem, pc, h, reg, frame⟩ := absStep_sound hu hp low hs ok.1.1 st
      exact ⟨q, 0, ok.2 q mem, pc, h, fun r hr => reg r (ok.1.2 r hr), frame, le_rfl⟩
    · contradiction

theorem lspan {b : Block} (hb : Valid b) (ordered : b.first ≤ b.stop) {s : MachineState}
    (hp : At b.first s) (hs : Holds (b.pre b.first) s) {T C : Nat} (hT : 2 ≤ T)
    (nsb : noBytes b.first (b.stop - b.first) = true)
    (endB : ∀ n, At b.stop n → Holds (b.pre b.stop) n → Keeps b s n → LowFrame s n →
       Safe n T C) :
    Safe s (T + b.time b.first) (C + b.weight b.first) := by
  suffices run : ∀ fuel p z, b.first ≤ p → p ≤ b.stop → At p z → Holds (b.pre p) z →
      Keeps b s z → LowFrame s z → b.time p = fuel →
      Safe z (T + b.time p) (C + b.weight p) by
    exact run _ b.first s le_rfl ordered hp hs (fun _ _ => rfl) (LowFrame.refl s) rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h f ih =>
    intro p z start finish pc hold keep low large
    by_cases done : p = b.stop
    · subst p
      rw [hb.2.1, Nat.add_zero]
      exact (endB z pc hold keep low).mono (by omega) le_rfl
    have ok := hb.2.2 p start (by omega)
    cases hi : instr p with
    | none => simp [row, hi] at ok
    | some i =>
      apply one pc hi
      intro n fee move
      obtain ⟨q, d, edgeOk, pc', hold', kept, fr, cost⟩ := ltransfer pc (by have := hb.1; omega)
        hold ok hi move (fun a v off e =>
          noBytes_spec _ _ nsb p start (by omega) a v off (hi.trans (congrArg some e)))
      unfold edge at edgeOk
      split at edgeOk
      · rename_i bad
        rw [bad] at pc'
        have : d = 0 := of_decide_eq_true edgeOk
        exact ⟨2, 0, by
          have tt : 0 < b.time p := by unfold Block.time; omega
          omega, by omega, reject pc'⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at edgeOk
      obtain ⟨⟨lo, hi', less, pays⟩, le⟩ := edgeOk
      refine ⟨T + b.time q.1, C + b.weight q.1, by omega, by omega, ?_⟩
      exact ih (b.time q.1) (by omega) q.1 n lo hi' pc' (holds_of_ale hold' le)
        (fun r hr => (kept r hr).trans (keep r hr)) (low.trans fr) rfl

/-! ### Mark counts on node intervals -/

def cntR (s : MachineState) (a b : Nat) : Nat :=
  ((Finset.Icc a b).filter fun j => mb s (1024 + j) ≠ 0).card

theorem cntR_split (s : MachineState) {a b : Nat} (h : a ≤ b) :
    cntR s a b = (if mb s (1024 + a) = 0 then 0 else 1) + cntR s (a + 1) b := by
  have g : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  unfold cntR
  rw [g, Finset.filter_insert]
  by_cases hz : mb s (1024 + a) = 0
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    try omega
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
    try omega

theorem cntR_empty (s : MachineState) {a b : Nat} (h : b < a) : cntR s a b = 0 := by
  unfold cntR
  rw [Finset.Icc_eq_empty (by omega)]
  rfl

theorem mb_frame {s n : MachineState} (h : LowFrame s n) {a : Nat} (h1 : 1024 ≤ a) (h2 : a < 1536) :
    mb n a = mb s a := by
  simp only [mb, MachineState.getByte, MachineState.getMem]
  rw [h _ (by rw [align_toNat, BitVec.toNat_ofNat, two_pow_64]; omega)
          (by rw [align_toNat, BitVec.toNat_ofNat, two_pow_64]; omega)]

theorem cntR_le (s : MachineState) : cntR s 32 53 + cntR s 16 20 ≤ (flags s 127).card := by
  unfold cntR flags
  have hd : Disjoint ((Finset.Icc 32 53).filter fun j => mb s (1024 + j) ≠ 0)
      ((Finset.Icc 16 20).filter fun j => mb s (1024 + j) ≠ 0) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  rcases hj with ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩
  · exact ⟨⟨by omega, by omega⟩, hp⟩
  · exact ⟨⟨by omega, by omega⟩, hp⟩

theorem holds_one {s : MachineState} {x : Reg} {l h : Nat}
    (hx : l ≤ regs s x ∧ regs s x ≤ h) : Holds [(x.toNat, ⟨l, h⟩)] s := by
  intro r
  simp only [aget]
  split
  · rename_i e; rw [← reg_toNat_inj e]; exact hx
  exact Itv.mem_top _

/-! ### One guarded node -/

theorem capnode {b : Block} (hb : Valid b) {s : MachineState} {pc m skip T C : Nat}
    {off12 : BitVec 12} {off13 : BitVec 13}
    (hp : At pc s) (small : pc + 2 < 15367)
    (hl : instr pc = some (.LBU .x1 .x0 off12)) (hm : (signExtend12 off12).toNat = m)
    (hbq : instr (pc + 1) = some (.BEQ .x1 .x0 off13))
    (htg : tgt (pc + 1) (signExtend13 off13).toNat = some skip)
    (hf : b.first = pc + 2) (hs : b.stop = skip) (ord : b.first ≤ b.stop) (hw : b.weight b.first ≤ 1)
    (hpre : b.pre b.first = [(9, ⟨16384, 16384⟩)]) (hk : Reg.x9 ∈ b.keep)
    (nsb : noBytes b.first (b.stop - b.first) = true) (hT : 2 ≤ T)
    (h9 : regs s .x9 = 16384)
    (tail : ∀ n, At skip n → regs n .x9 = 16384 → LowFrame s n → Safe n T C) :
    Safe s (T + b.time b.first + 2) (C + if mb s m = 0 then 0 else 1) := by
  rw [show T + b.time b.first + 2 = (T + b.time b.first + 1) + 1 by omega]
  apply ordinary hp hl rfl rfl
  intro _
  set s1 := execInstrBr s (.LBU .x1 .x0 off12)
  have p1 : At (pc + 1) s1 := pc_next hp (by omega)
  have addr : s.getReg .x0 + signExtend12 off12 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm]
    change (0 + m) % 2 ^ 64 = m % 2 ^ 64
    rw [Nat.zero_add]
  have v1 : regs s1 .x1 = (mb s m).toNat := by
    simp only [s1, execInstrBr, regs, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0), addr, mb]
    exact BitVec.toNat_setWidth_of_le (by decide)
  have r9 : regs s1 .x9 = regs s .x9 := by
    simp [s1, regs, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne]
  have f1 : LowFrame s s1 := fun _ _ _ => rfl
  apply ordinary p1 hbq rfl rfl
  intro _
  by_cases hz : (s1.getReg .x1 == s1.getReg .x0) = true
  · -- mark clear: skip
    have hz' : mb s m = 0 := by
      have e : s1.getReg .x1 = s1.getReg .x0 := by simpa using hz
      have e2 := congrArg BitVec.toNat e
      change regs s1 .x1 = 0 at e2
      rw [v1] at e2
      exact BitVec.eq_of_toNat_eq e2
    have pn : At skip (execInstrBr s1 (.BEQ .x1 .x0 off13)) := by
      simp only [execInstrBr, hz, ↓reduceIte]
      exact pc_branch p1 (signExtend13 off13) rfl htg
    have n9 : regs (execInstrBr s1 (.BEQ .x1 .x0 off13)) .x9 = 16384 := by
      simp only [execInstrBr, hz, ↓reduceIte, regs, MachineState.getReg_setPC]
      exact r9.trans h9
    have fn : LowFrame s (execInstrBr s1 (.BEQ .x1 .x0 off13)) := by
      intro a h1 h2; simp only [execInstrBr, hz, ↓reduceIte]; rfl
    exact (tail _ pn n9 fn).mono (by omega) (by omega)
  · -- mark set: one call
    have hnz : mb s m ≠ 0 := by
      intro e
      apply hz
      have : regs s1 .x1 = regs s1 .x0 := by rw [v1, e]; rfl
      simpa using BitVec.eq_of_toNat_eq this
    have hz2 : (s1.getReg .x1 == s1.getReg .x0) = false := by simpa using hz
    set s2 := execInstrBr s1 (.BEQ .x1 .x0 off13)
    have p2 : At b.first s2 := by
      rw [hf]
      simp only [s2, execInstrBr, hz2, Bool.false_eq_true, ↓reduceIte]
      exact pc_next p1 (by omega)
    have r92 : regs s2 .x9 = 16384 := by
      simp only [s2, execInstrBr, hz2, Bool.false_eq_true, ↓reduceIte, regs, MachineState.getReg_setPC]
      exact r9.trans h9
    have f2 : LowFrame s s2 := by
      intro a h1 h2; simp only [s2, execInstrBr, hz2, Bool.false_eq_true, ↓reduceIte]; rfl
    have run := lspan hb ord p2 (by rw [hpre]; exact holds_one (x := .x9) ⟨r92.ge, r92.le⟩)
      (C := C) hT nsb (by
        intro n hn _ kn fn
        have n9 : regs n .x9 = 16384 := (congrArg BitVec.toNat (kn .x9 hk)).trans r92
        exact tail n (hs ▸ hn) n9 (f2.trans fn))
    rw [if_neg hnz]
    exact run.mono (by omega) (by omega)

/-- `capnode` with the mark count of an entry state `s0`, for a node `a` of an interval `[a, e]`. -/
theorem cap_link {b : Block} (hb : Valid b) {s0 z : MachineState} {pc a e skip R T : Nat}
    {off12 : BitVec 12} {off13 : BitVec 13}
    (hz : At pc z) (small : pc + 2 < 15367)
    (hl : instr pc = some (.LBU .x1 .x0 off12)) (hm : (signExtend12 off12).toNat = 1024 + a)
    (hbq : instr (pc + 1) = some (.BEQ .x1 .x0 off13))
    (htg : tgt (pc + 1) (signExtend13 off13).toNat = some skip)
    (hf : b.first = pc + 2) (hs : b.stop = skip) (ord : b.first ≤ b.stop) (hw : b.weight b.first ≤ 1)
    (hpre : b.pre b.first = [(9, ⟨16384, 16384⟩)]) (hk : Reg.x9 ∈ b.keep)
    (nsb : noBytes b.first (b.stop - b.first) = true) (hT : 2 ≤ T)
    (ha : a ≤ e) (he : e ≤ 511)
    (h9 : regs z .x9 = 16384) (fr : LowFrame s0 z)
    (next : ∀ n, At skip n → regs n .x9 = 16384 → LowFrame s0 n →
      Safe n T (cntR s0 (a + 1) e + R)) :
    Safe z (T + b.time b.first + 2) (cntR s0 a e + R) := by
  have run := capnode hb hz small hl hm hbq htg hf hs ord hw hpre hk nsb hT h9
    (C := cntR s0 (a + 1) e + R) (fun n hn n9 fn => next n hn n9 (fr.trans fn))
  rw [mb_frame fr (by omega) (by omega)] at run
  rw [cntR_split s0 ha]
  exact run.mono le_rfl (by omega)

/-- An `addi x14,x14,192` between two T nodes. -/
theorem cap_bump {s0 z : MachineState} {p T C : Nat} (hz : At p z) (small : p < 15367)
    (hi : instr p = some (.ADDI .x14 .x14 192))
    (h9 : regs z .x9 = 16384) (fr : LowFrame s0 z)
    (next : ∀ n, At (p + 1) n → regs n .x9 = 16384 → LowFrame s0 n → Safe n T C) :
    Safe z (T + 1) C := by
  apply ordinary hz hi rfl rfl
  intro _
  apply next (execInstrBr z (.ADDI .x14 .x14 192)) (pc_next hz (by omega))
  · simp only [regs, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact h9
  · intro a h1 h2; exact fr a h1 h2

end C19B
