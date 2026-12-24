import CommitGolfCandidate.C20E.CapStep
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2600000
def Succeeds (o : Oracle) (s : MachineState) := WP o s (fun e _ => e = .success)

theorem root_blocks : ∀ k < 4, covers (5294+4*k) (compareCode 5294 .x8 .x26 k) = true := by
  intro k hk;interval_cases k <;> decide +kernel

theorem accepting (o : Oracle) {s : MachineState} (pc : At 5310 s) : Succeeds o s := by
  let l := [Instr.ADDI .x5 .x0 1,.ADDI .x10 .x0 0]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5310 l = true by decide +kernel)
    (by sym [l])
  have h := halt_step (o := o) (show At 5312 (seq s l) from a) (by decide +kernel) rfl
  have z : (seq s l).getReg .x10 = 0 := rfl
  rw [ite_eq_left z] at h
  exact wp_reach r (wp_stop h rfl)

theorem root_accept (o : Oracle) {d : DigestTape} {p : Positions} {s : MachineState}
    (pos : 0 < p.card) (pc : At 5293 s) (h : CapState o d p s 0) : Succeeds o s := by
  have val := h.ready.computed 9 1 le_rfl (by unfold C19B.Op.lvl;decide) (by decide) (root_set p pos)
  let l := [Instr.ADDI .x26 .x9 32]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5293 l = true by decide +kernel)
    (by sym [l])
  have x26 : (seq s l).getReg .x26 = bv (addr 1) := by rw [show (seq s l).getReg .x26 =
    s.getReg .x9 + signExtend12 32 from rfl,h.regs.x9];rfl
  obtain ⟨t,rt,at',_⟩ := matchDigest o (show At 5294 (seq s l) from a) (by decide) root_blocks
    h.regs.x8 x26 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by unfold addr;decide) (by unfold addr;decide)
    (h.lock.root.trans val.symm)
  exact wp_reach (r.trans rt) (accepting o at')

theorem cap_dec (o : Oracle) {s : MachineState} {n : Nat} {d : DigestTape} {p : Positions}
    (pc : At 5291 s) (g : CapRegs s (n+1)) (hi : n < 255)
    (l : Locked (gradedHeap o.compression d) p s)
    (v : Ready (gradedHeap o.compression d) (sortedGroups p) s n) :
    ∃ t, Reach o s t [] ∧ At (if n=0 then 5293 else 5281) t ∧ CapState o d p t n := by
  let code := [Instr.ADDI .x26 .x26 4095]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5291 code = true by decide +kernel)
    (by sym [code])
  let u := seq s code
  have x26 : u.getReg .x26 = bv n := by
    change s.getReg .x26 + signExtend12 4095 = _
    rw [g.x26,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl,BitVec.add_zero]
  have eq : u.getReg .x26 = u.getReg .x0 ↔ n=0 := by
    rw [x26];exact bv_inj (by omega) (by decide : 0 < W64)
  have run := one_step (o := o) (i := .BNE .x26 .x0 8148) (show At 5292 u from a) (by decide +kernel) (by simp) rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq] at run
  have step (w : Word) : CapState o d p (u.setPC w) n :=
    ⟨⟨g.x5,g.x8,g.x9,g.x11,g.x13,x26⟩,⟨l.marks,l.root⟩,⟨v.supplied,v.computed⟩⟩
  by_cases hz : n=0
  · simp only [hz,not_true_eq_false,↓reduceIte] at run
    rw [ite_eq_left hz]
    exact ⟨_,r.trans run,at_step a (by decide),step _⟩
  · simp only [hz,not_false_eq_true,↓reduceIte] at run
    rw [ite_eq_right hz]
    exact ⟨_,r.trans run,C19B.pc_branch (show At 5292 u from a) (signExtend13 8148) rfl (by decide +kernel),step _⟩

theorem cap_loop (o : Oracle) {d : DigestTape} {p : Positions} (pos : 0 < p.card)
    {s : MachineState} {n : Nat} (hi : n ≤ 255)
    (pc : At (if n=0 then 5293 else 5281) s) (h : CapState o d p s n) :
    Succeeds o s := by
  induction n generalizing s with
  | zero => exact root_accept o pos pc h
  | succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero n)] at pc
    obtain ⟨u,L,r,a,g,l,v⟩ := cap_body o pc h (by omega) (by omega)
    obtain ⟨t,rt,at',state⟩ := cap_dec o a g hi l v
    exact wp_reach (r.trans rt) (ih (by omega) at' state)

private theorem decA_cov : covers 14342 [Instr.ADDI .x26 .x26 4095, .ADDI .x1 .x0 256] = true := by decide +kernel
private theorem decA_op : instr 14344 = some (.BGEU .x26 .x1 7964) := by decide +kernel
private theorem decA_opj : instr 14345 = some (.JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (14345 - 5281)))) := by decide +kernel

private theorem CapRegs.setPC {s : MachineState} {n : Nat} {w : Word} (h : CapRegs s n) :
    CapRegs (s.setPC w) n :=
  ⟨h.x5, h.x8, h.x9, h.x11, h.x13, h.x26⟩

theorem decrementA (o : Oracle) {s : MachineState} {n : Nat}
    (pc : At 14342 s) (g : CapRegs s (n+1)) (lo : 255 ≤ n) (hi : n < 511) :
    ∃ t, Reach o s t [] ∧ At (if n=255 then 5281 else 14287) t ∧ CapRegs t n ∧ t.mem = s.mem := by
  let code := [Instr.ADDI .x26 .x26 4095, .ADDI .x1 .x0 256]
  have ok : linearOK s code := by
    simp only [linearOK, code, ordinaryStep, execInstrBr, memoryArgumentsValid, memAccess, MachineState.setPC, ↓reduceIte]
    exact ⟨by decide, trivial, trivial, by decide, trivial, trivial, trivial⟩
  obtain ⟨r,a⟩ := straight (o := o) pc decA_cov ok
  let u := seq s code
  have x26 : u.getReg .x26 = bv n := by
    change s.getReg .x26 + signExtend12 4095 = _
    rw [g.x26,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl,BitVec.add_zero]
  have x1 : u.getReg .x1 = bv 256 := rfl
  have um : u.mem = s.mem := rfl
  have ug : ∀ q, q ≠ .x1 → q ≠ .x26 → u.getReg q = s.getReg q := by
    intro q h1 h26
    simp [u, code, seq, List.foldl, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h1, h26]
  have run := one_step (o := o) (i := .BGEU .x26 .x1 7964) (show At 14344 u from a) decA_op (by simp) rfl
  simp only [execInstrBr] at run
  have hult : (u.getReg .x26).ult (u.getReg .x1) = decide (n < 256) := by
    rw [x26, x1, ult_bv (by omega) (by decide)]
  rw [hult] at run
  by_cases hz : n = 255
  · have hlt : decide (n < 256) = true := by simp [hz]
    simp only [hlt] at run
    let v := u.setPC (u.pc + 4)
    have av : At 14345 v := at_step a (by decide)
    obtain ⟨t,rt,at',G,M,_⟩ := jal_back (o := o) 5281 av decA_opj (by decide) (by decide)
    rw [ite_eq_left hz]
    refine ⟨t,(r.trans run).trans rt,at',⟨?_,?_,?_,?_,?_,?_⟩,(show t.mem = v.mem from funext M).trans um⟩
    · rw [G]; exact (ug .x5 (by decide) (by decide)).trans g.x5
    · rw [G]; exact (ug .x8 (by decide) (by decide)).trans g.x8
    · rw [G]; exact (ug .x9 (by decide) (by decide)).trans g.x9
    · rw [G]; exact (ug .x11 (by decide) (by decide)).trans g.x11
    · rw [G]; exact (ug .x13 (by decide) (by decide)).trans g.x13
    · rw [G]; exact x26
  · have hlt : decide (n < 256) = false := by simp; omega
    simp only [hlt] at run
    rw [ite_eq_right hz]
    have hg : CapRegs u n :=
      ⟨(ug .x5 (by decide) (by decide)).trans g.x5,
       (ug .x8 (by decide) (by decide)).trans g.x8,
       (ug .x9 (by decide) (by decide)).trans g.x9,
       (ug .x11 (by decide) (by decide)).trans g.x11,
       (ug .x13 (by decide) (by decide)).trans g.x13,
       x26⟩
    have at' : At 14287 (u.setPC (u.pc + signExtend13 7964)) := by
      unfold At
      change (u.pc + signExtend13 7964).toNat = 4096 + 4 * 14287
      have hu : u.pc.toNat = 4096 + 4 * 14344 := a
      have hse : (signExtend13 7964).toNat = 2 ^ 64 - 228 := by decide
      rw [BitVec.toNat_add, hu, hse]
      omega
    exact ⟨u.setPC (u.pc + signExtend13 7964), r.trans run, at', hg.setPC, um⟩

theorem cap_loopA (o : Oracle) {d : DigestTape} {p : Positions} (pos : 0 < p.card)
    {s : MachineState} {n : Nat} (lo : 255 ≤ n) (hi : n ≤ 511)
    (pc : At (if n=255 then 5281 else 14287) s) (h : CapState o d p s n) (pad : PadOK s) :
    Succeeds o s := by
  induction k : n - 255 generalizing s n with
  | zero =>
    have hn : n = 255 := by omega
    subst hn
    rw [ite_eq_left rfl] at pc
    exact cap_loop o pos le_rfl pc h
  | succ m ih =>
    have hn : n ≠ 255 := by omega
    rw [ite_eq_right hn] at pc
    obtain ⟨u,L,r,a,g,upad,l,v⟩ := cap_bodyA o pc h pad (by omega) (by omega)
    have gn : CapRegs u ((n - 1) + 1) := by rwa [show n - 1 + 1 = n by omega]
    obtain ⟨t,rt,at',gt,tm⟩ := decrementA o a gn (by omega) (by omega)
    have state : CapState o d p t (n - 1) :=
      ⟨gt,
       l.move (fun _ _ _ => by unfold MachineState.getByte MachineState.getMem; rw [tm])
         (fun _ _ _ => by unfold MachineState.getByte MachineState.getMem; rw [tm]),
       ⟨fun q hq => (nw_of_mem tm _ _).trans (v.supplied q hq),
        fun e q he b lt hit => (nw_of_mem tm _ _).trans (v.computed e q he b lt hit)⟩⟩
    have tpad : PadOK t :=
      ⟨by rw [show t.getMem (bv 160) = u.getMem (bv 160) from congrFun tm _]; exact upad.1,
       by rw [show t.getMem (bv 168) = u.getMem (bv 168) from congrFun tm _]; exact upad.2.1,
       by rw [show t.getMem (bv 176) = u.getMem (bv 176) from congrFun tm _]; exact upad.2.2.1,
       by rw [show t.getMem (bv 184) = u.getMem (bv 184) from congrFun tm _]; exact upad.2.2.2⟩
    exact wp_reach (r.trans rt) (ih (by omega) (by omega) at' state tpad (by omega))

end C20E
