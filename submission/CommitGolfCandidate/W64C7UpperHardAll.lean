import CommitGolfCandidate.W64C7UpperHardRun

namespace CommitGolfCandidate.W64C7.UpperHard
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.Sampling
open W64.Upper (BaseRegs Cursor)
open GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 3600000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits QuartetCommit.physicalHeap
  iterTrace fixedIter

/-! ### `hard_group_run`, `hard_groups_run`, `hard_level_run`, `hard_all_run` -/

def groupTrace (sp : Spec) : Nat → Nat → Nat → MachineState → W64.Seg.Trace
  | 0, _, _, s => Pure.pure s
  | m + 1, u, nb, s => iterTrace sp u nb s >>= groupTrace sp m (u + 1) nb

def fixedGroup (o : Oracle) (sp : Spec) : Nat → Nat → Nat → MachineState → MachineState
  | 0, _, _, s => s
  | m + 1, u, nb, s => fixedGroup o sp m (u + 1) nb (fixedIter o sp u nb s)

theorem counted_group (o : Oracle) (sp : Spec) (hsp : sp ∈ specs) (m u nb : Nat) (s : MachineState) :
    o.run (groupTrace sp m u nb s) = Pure.pure (fixedGroup o sp m u nb s, m * sp.k) := by
  induction m generalizing u s with
  | zero => simpa [groupTrace, fixedGroup] using oracle_run_pure o s
  | succ m ih =>
    rw [groupTrace, oracle_run_bind, counted_iter o sp hsp u nb s, pure_bind]; dsimp only
    rw [ih, pure_bind, fixedGroup, Nat.succ_mul, Nat.add_comm (m * sp.k)]

theorem group_run (sp : Spec) (hsp : sp ∈ specs) (m u nb rem : Nat)
    (hu : u + m ≤ sp.unroll) (hn : u + m ≤ nb) (hhi : nb < 65536) (s : MachineState)
    (st : HardLvl s sp nb rem) (pc : s.pc = wordPC (sp.startPC + 7 + u * iterLen sp)) :
    W64.Seg.Runs img s (groupTrace sp m u nb s) (m * iterLen sp) (m * sp.k) := by
  induction m generalizing u s with
  | zero => simp [groupTrace, W64.Seg.Runs, Execution.charge]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * iterLen sp), Nat.succ_mul, Nat.add_comm (m * sp.k), groupTrace]
    apply W64.Seg.compose (hard_iter_run sp hsp u nb rem (by omega) (by omega) hhi s st pc)
    intro t ht
    obtain ⟨st', pc'⟩ := hard_iter_post sp hsp u nb rem (by omega) (by omega) hhi s t st pc ht
    exact ih (u + 1) (by omega) (by omega) t st' pc'

theorem group_post (sp : Spec) (hsp : sp ∈ specs) (m u nb rem : Nat)
    (hu : u + m ≤ sp.unroll) (hn : u + m ≤ nb) (hhi : nb < 65536) (s t : MachineState)
    (st : HardLvl s sp nb rem) (pc : s.pc = wordPC (sp.startPC + 7 + u * iterLen sp))
    (hit : t ∈ support (groupTrace sp m u nb s)) :
    HardLvl t sp nb rem ∧ t.pc = wordPC (sp.startPC + 7 + (u + m) * iterLen sp) := by
  induction m generalizing u s with
  | zero => simp only [groupTrace, support_pure, Set.mem_singleton_iff] at hit; subst t; simpa using ⟨st, pc⟩
  | succ m ih =>
    rw [groupTrace, mem_support_bind_iff] at hit
    obtain ⟨v, hv, ht⟩ := hit
    obtain ⟨sv, pv⟩ := hard_iter_post sp hsp u nb rem (by omega) (by omega) hhi s v st pc hv
    simpa [show u + 1 + m = u + (m + 1) by omega] using
      ih (u + 1) (by omega) (by omega) v sv pv ht

private theorem bne_getReg (s : MachineState) (r₁ r₂ q : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r₁ r₂ imm)).getReg q = s.getReg q := by
  simp only [execInstrBr]; split <;> rfl

private theorem bne_getMem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE r₁ r₂ imm)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl

private theorem signExtend13_neg (k : Nat) (hk : 0 < k) (hhi : k < 4096) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2^64 - k) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend13
  have hmsb : (BitVec.ofNat 13 (8192 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

def beforeGrp (sp : Spec) (t : MachineState) : MachineState :=
  let ab := if sp.unroll = 64 then
    execInstrBr (execInstrBr t (.ADDI .x24 .x28 (BitVec.ofNat 12 2048)))
      (.ADDI .x28 .x24 (BitVec.ofNat 12 2048))
    else
      execInstrBr (execInstrBr t
        (.ADDI .x24 .x24 (BitVec.ofNat 12 (4096 - 64 * sp.unroll))))
        (.ADDI .x28 .x28 (BitVec.ofNat 12 (4096 - 64 * sp.unroll)))
  execInstrBr ab (.ADDI .x25 .x25 (BitVec.ofNat 12 (4096 - 32 * sp.unroll)))

def stepGrp (sp : Spec) (t : MachineState) : MachineState :=
  execInstrBr (beforeGrp sp t)
    (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))

private theorem stepGrp_reg_other (sp : Spec) (t : MachineState) (q : Reg)
    (h24 : q ≠ .x24) (h28 : q ≠ .x28) (h25 : q ≠ .x25) (h26 : q ≠ .x26) :
    (stepGrp sp t).getReg q = t.getReg q := by
  unfold stepGrp beforeGrp; rw [bne_getReg]
  by_cases hw : sp.unroll = 64 <;>
    simp [hw, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h24, h28, h25, h26]

private theorem spec_unroll_ne64_le32 (sp : Spec) (hsp : sp ∈ specs) (hw : sp.unroll ≠ 64) :
    sp.unroll ≤ 32 := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

private theorem stepGrp_x24 (sp : Spec) (hsp : sp ∈ specs) (t : MachineState) (nb : Nat)
    (hle : sp.unroll ≤ nb) (hnb : 96 ≤ nb) (hhi : nb < 65536)
    (hx24 : t.getReg .x24 = wordAddress (treeWord (2 * nb)))
    (hx28 : t.getReg .x28 = wordAddress (treeWord (2 * (nb - 32)))) :
    (stepGrp sp t).getReg .x24 = wordAddress (treeWord (2 * (nb - sp.unroll))) := by
  have hun := spec_unroll_bounds sp hsp
  unfold stepGrp beforeGrp; rw [bne_getReg]
  by_cases hw : sp.unroll = 64
  · rw [hw]
    simp only [ite_true, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, false_and, and_false, ite_true]
    have h := x24_src_addr (nb - 32) 32 (by decide) (by omega) (by omega)
    rw [hx28]
    simpa [immSrc, show nb - 32 - 32 = nb - 64 by omega] using h
  · have hu32 := spec_unroll_ne64_le32 sp hsp hw
    simp only [hw, ite_false, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, false_and, and_self, ite_false, ite_true, hx24]
    have hmod : 4096 - 64 * sp.unroll = (4096 - 64 * sp.unroll) % 4096 := by omega
    rw [hmod]
    exact x24_src_addr nb sp.unroll hu32 hle hhi

private theorem stepGrp_x28 (sp : Spec) (hsp : sp ∈ specs) (t : MachineState) (nb : Nat)
    (hle : sp.unroll ≤ nb) (hnb : 96 ≤ nb) (hhi : nb < 65536)
    (hx24 : t.getReg .x24 = wordAddress (treeWord (2 * nb)))
    (hx28 : t.getReg .x28 = wordAddress (treeWord (2 * (nb - 32)))) :
    (stepGrp sp t).getReg .x28 = wordAddress (treeWord (2 * ((nb - sp.unroll) - 32))) := by
  have hun := spec_unroll_bounds sp hsp
  unfold stepGrp beforeGrp; rw [bne_getReg]
  by_cases hw : sp.unroll = 64
  · rw [if_pos hw]
    have hfirst : (execInstrBr t (.ADDI .x24 .x28 (BitVec.ofNat 12 2048))).getReg .x24 =
        wordAddress (treeWord (2 * (nb - 64))) := by
      simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx28]
      have h := x24_src_addr (nb - 32) 32 (by decide) (by omega) (by omega)
      simpa [immSrc, show nb - 32 - 32 = nb - 64 by omega] using h
    simp only [ite_true, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, false_and, and_false, ite_true, ite_false]
    have hsum : t.getReg .x28 + signExtend12 (BitVec.ofNat 12 2048) =
        wordAddress (treeWord (2 * (nb - 64))) := hfirst
    rw [hsum, hw]
    have h := x24_src_addr (nb - 64) 32 (by decide) (by omega) (by omega)
    simpa only [immSrc, show (4096 - 64 * 32) % 4096 = 2048 by decide, show nb - 64 - 32 = (nb - 64) - 32 by omega] using h
  · have hu32 := spec_unroll_ne64_le32 sp hsp hw
    simp only [hw, ite_false, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, false_and, and_self, ite_false, ite_true, hx28]
    have hmod : 4096 - 64 * sp.unroll = (4096 - 64 * sp.unroll) % 4096 := by omega
    rw [hmod]
    have h := x24_src_addr (nb - 32) sp.unroll hu32 (by omega) (by omega)
    simpa [show nb - 32 - sp.unroll = (nb - sp.unroll) - 32 by omega] using h

private theorem stepGrp_x25 (sp : Spec) (hsp : sp ∈ specs) (t : MachineState) (nb : Nat)
    (hle : sp.unroll ≤ nb) (hhi : nb < 65536)
    (hx25 : t.getReg .x25 = wordAddress (treeWord nb)) :
    (stepGrp sp t).getReg .x25 = wordAddress (treeWord (nb - sp.unroll)) := by
  have hun := spec_unroll_bounds sp hsp
  have h : (beforeGrp sp t).getReg .x25 = wordAddress (treeWord (nb - sp.unroll)) := by
    unfold beforeGrp
    by_cases hw : sp.unroll = 64
    · rw [if_pos hw]
      simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, false_and, and_false, ite_true, ite_false, hx25, show 4096 - 32 * 64 = 2048 by decide]
      rw [hw]
      simpa only [show 4096 - 32 * 64 = 2048 by decide, show (4096 - 32 * 64) % 4096 = 2048 by decide] using
        x25_dst_addr nb 64 (by decide) (by omega) hhi
    · have hu32 := spec_unroll_ne64_le32 sp hsp hw
      simp only [hw, ite_false, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, false_and, and_self, ite_false, ite_true, hx25]
      have hmod : 4096 - 32 * sp.unroll = (4096 - 32 * sp.unroll) % 4096 := by omega
      rw [hmod]
      exact x25_dst_addr nb sp.unroll hun.2 hle hhi
  unfold stepGrp; rw [bne_getReg]; exact h



private theorem beforeGrp_pc (sp : Spec) (t : MachineState)
    (pt : t.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp)) :
    (beforeGrp sp t).pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) := by
  unfold beforeGrp
  by_cases hw : sp.unroll = 64
  · rw [if_pos hw]
    rw [ord_pc_add trivial, ord_pc_add trivial, ord_pc_add trivial, pt,
      wordPC_add4, wordPC_add4, wordPC_add4]
  · rw [if_neg hw]
    rw [ord_pc_add trivial, ord_pc_add trivial, ord_pc_add trivial, pt,
      wordPC_add4, wordPC_add4, wordPC_add4]



private theorem stepGrp_sentinel (sp : Spec) (t : MachineState) (nb : Nat)
    (hx26 : t.getReg .x26 = wordAddress (treeWord (sp.cnt - 1))) :
    (stepGrp sp t).getReg .x26 = wordAddress (treeWord (sp.cnt - 1)) ∧
    (beforeGrp sp t).getReg .x26 = wordAddress (treeWord (sp.cnt - 1)) := by
  have hval : (beforeGrp sp t).getReg .x26 = wordAddress (treeWord (sp.cnt - 1)) := by
    unfold beforeGrp
    by_cases hw : sp.unroll = 64 <;>
      simp [hw, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx26]
  exact ⟨by unfold stepGrp beforeGrp; rw [bne_getReg]; exact hval, hval⟩

private theorem spec_cnt_lt (sp : Spec) (hsp : sp ∈ specs) : sp.cnt < 65536 := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem spec_cnt_pos (sp : Spec) (hsp : sp ∈ specs) : 0 < sp.cnt := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem sub_group (u c n k : Nat) (hu : 0 < u)
    (hshape : n = u * (k + 2) + (c - 1)) :
    n - u = u * (k + 1) + (c - 1) ∧ n - u ≠ c - 1 := by
  have heq : n - u = u * (k + 1) + (c - 1) := by
    rw [hshape, show u * (k + 2) = u + u * (k + 1) by ring]
    omega
  refine ⟨heq, by
    rw [heq]
    have hp : 0 < u * (k + 1) := Nat.mul_pos hu (by omega)
    omega⟩

private theorem treeWord_addr_ne {a b : Nat} (ha : a < 65536) (hb : b < 65536) (hne : a ≠ b) :
    wordAddress (treeWord a) ≠ wordAddress (treeWord b) := by
  intro heq
  have hv := congrArg BitVec.toNat heq
  unfold wordAddress treeWord at hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (516 + 32 * 2 ^ 24 + 4 * a) < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (516 + 32 * 2 ^ 24 + 4 * b) < 2 ^ 64)] at hv
  exact hne (by omega)

private theorem stepGrp_mem_eq (sp : Spec) (t : MachineState) (a : Word) :
    (stepGrp sp t).getMem a = t.getMem a := by
  unfold stepGrp beforeGrp; rw [bne_getMem]
  by_cases hw : sp.unroll = 64 <;> simp [hw, execInstrBr]

private theorem stepGrp_run4 (sp : Spec) (hsp : sp ∈ specs) (t : MachineState)
    (pt : t.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp)) :
    W64.Seg.Runs img t (Pure.pure (stepGrp sp t)) 4 0 := by
  have props := spec_props sp hsp
  have hee := (List.all_eq_true.mp edge_code_eq) sp hsp
  have hed := (List.all_eq_true.mp edge_dec) sp hsp
  let base := sp.startPC + 7 + sp.unroll * iterLen sp
  have fe (j : Nat) (hj : j < 4) (x : MachineState) (hx : x.pc = wordPC (base + j)) :=
    fetch_from_slice base j (hardEdgeWords sp) (edgeInstrs sp) hee hed (by by_cases hw : sp.unroll = 64 <;> simp [edgeInstrs, hw] at hj ⊢ <;> omega) (by have := props.1; dsimp [base]; omega) x hx
  by_cases hw : sp.unroll = 64
  · subst_vars
    have r0 := step1 (by simpa [edgeInstrs, hw] using fe 0 (by decide) t (by simpa [base] using pt)) (ord_step trivial rfl)
    set t1 := execInstrBr t (.ADDI .x24 .x28 (BitVec.ofNat 12 2048))
    have pt1 : t1.pc = wordPC (base + 1) := by rw [ord_pc_add trivial, pt, wordPC_add4]
    have r1 := step1 (by simpa [edgeInstrs, hw] using fe 1 (by decide) t1 pt1) (ord_step trivial rfl)
    set t2 := execInstrBr t1 (.ADDI .x28 .x24 (BitVec.ofNat 12 2048))
    have pt2 : t2.pc = wordPC (base + 2) := by rw [ord_pc_add trivial, pt1, wordPC_add4]
    have r2 := step1 (by simpa [edgeInstrs, hw] using fe 2 (by decide) t2 pt2) (ord_step trivial rfl)
    set t3 := execInstrBr t2 (.ADDI .x25 .x25 (BitVec.ofNat 12 (4096 - 32 * sp.unroll)))
    have pt3 : t3.pc = wordPC (base + 3) := by rw [ord_pc_add trivial, pt2, wordPC_add4]
    have r3 := step1 (by simpa [edgeInstrs, hw] using fe 3 (by decide) t3 pt3) (ord_step trivial rfl)
    apply W64.Seg.deterministic
    intro fuel
    have f0 : fetch img t = some (.base (.ADDI .x24 .x28 (BitVec.ofNat 12 2048))) := by
      simpa [edgeInstrs, hw] using fe 0 (by decide) t (by simpa [base] using pt)
    have f1 : fetch img t1 = some (.base (.ADDI .x28 .x24 (BitVec.ofNat 12 2048))) := by
      simpa [edgeInstrs, hw] using fe 1 (by decide) t1 pt1
    have f2 : fetch img t2 = some (.base (.ADDI .x25 .x25 (BitVec.ofNat 12 (4096 - 32 * sp.unroll)))) := by
      simpa [edgeInstrs, hw] using fe 2 (by decide) t2 pt2
    have f3 : fetch img t3 = some (.base (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))) := by
      simpa [edgeInstrs, hw] using fe 3 (by decide) t3 pt3
    rw [show 4 + fuel = (((fuel + 1) + 1) + 1) + 1 by omega,
      execute_ordinary_step img _ t t1 _ true f0 (ord_step trivial rfl),
      execute_ordinary_step img _ t1 t2 _ true f1 (ord_step trivial rfl),
      execute_ordinary_step img _ t2 t3 _ true f2 (ord_step trivial rfl),
      execute_ordinary_step img _ t3 _ fuel true f3 (ord_step trivial rfl)]
    rw [show stepGrp sp t = execInstrBr t3
      (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3)))) by
      unfold stepGrp beforeGrp; rw [if_pos hw]]
    simp only [bind_assoc, pure_bind, instructionCycles, Execution.charge]
    apply bind_congr; intro z; apply congrArg Pure.pure
    cases z; simp [Execution.charge, instructionCycles]; omega

  · have r0 := step1 (by simpa [edgeInstrs, hw] using fe 0 (by decide) t (by simpa [base] using pt)) (ord_step trivial rfl)
    set t1 := execInstrBr t (.ADDI .x24 .x24 (BitVec.ofNat 12 (4096 - 64 * sp.unroll)))
    have pt1 : t1.pc = wordPC (base + 1) := by rw [ord_pc_add trivial, pt, wordPC_add4]
    have r1 := step1 (by simpa [edgeInstrs, hw] using fe 1 (by decide) t1 pt1) (ord_step trivial rfl)
    set t2 := execInstrBr t1 (.ADDI .x28 .x28 (BitVec.ofNat 12 (4096 - 64 * sp.unroll)))
    have pt2 : t2.pc = wordPC (base + 2) := by rw [ord_pc_add trivial, pt1, wordPC_add4]
    have r2 := step1 (by simpa [edgeInstrs, hw] using fe 2 (by decide) t2 pt2) (ord_step trivial rfl)
    set t3 := execInstrBr t2 (.ADDI .x25 .x25 (BitVec.ofNat 12 (4096 - 32 * sp.unroll)))
    have pt3 : t3.pc = wordPC (base + 3) := by rw [ord_pc_add trivial, pt2, wordPC_add4]
    have r3 := step1 (by simpa [edgeInstrs, hw] using fe 3 (by decide) t3 pt3) (ord_step trivial rfl)
    rw [show stepGrp sp t = execInstrBr t3 (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3)))) by
      simp only [stepGrp, beforeGrp, hw, ite_false, t3, t2, t1]]
    exact seq_runs r0 (seq_runs r1 (seq_runs r2 r3))


def fgStep (o : Oracle) (sp : Spec) (p : Nat × MachineState) : Nat × MachineState :=
  (p.1 - sp.unroll, stepGrp sp (fixedGroup o sp sp.unroll 0 p.1 p.2))

def fgIter (o : Oracle) (sp : Spec) : Nat → Nat × MachineState → Nat × MachineState
  | 0, p => p
  | g + 1, p => fgIter o sp g (fgStep o sp p)

def groupsTrace (sp : Spec) : Nat → Nat → MachineState → W64.Seg.Trace
  | 0, _, s => Pure.pure s
  | g + 1, n, s => groupTrace sp sp.unroll 0 n s >>= fun t => groupsTrace sp g (n - sp.unroll) (stepGrp sp t)

def fixedGroups (o : Oracle) (sp : Spec) (g n : Nat) (s : MachineState) : MachineState :=
  (fgIter o sp g (n, s)).2

theorem counted_groups (o : Oracle) (sp : Spec) (hsp : sp ∈ specs) (g n : Nat) (s : MachineState) :
    o.run (groupsTrace sp g n s) = Pure.pure (fixedGroups o sp g n s, g * (sp.unroll * sp.k)) := by
  induction g generalizing n s with
  | zero =>
    change o.run (Pure.pure s) = Pure.pure (s, 0 * (sp.unroll * sp.k))
    rw [Nat.zero_mul]; exact oracle_run_pure o s
  | succ g ih =>
    rw [groupsTrace, oracle_run_bind, counted_group o sp hsp sp.unroll 0 n s, pure_bind]; dsimp only
    rw [ih, pure_bind]
    simp [fixedGroups, fgIter, fgStep, Nat.succ_mul, Nat.add_comm]

private theorem spec_cnt_256 (sp : Spec) (hsp : sp ∈ specs) : 256 ≤ sp.cnt := by
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem groups_run (sp : Spec) (hsp : sp ∈ specs) (g n : Nat)
    (hg : 1 ≤ g) (hgmax : g ≤ sp.cnt / sp.unroll) (hn : sp.unroll * g ≤ n) (hhi : n < 65536) (s : MachineState)
    (st : HardLvl s sp n g) (pc : s.pc = wordPC (sp.startPC + 7)) :
    W64.Seg.Runs img s (groupsTrace sp g n s) (g * (sp.unroll * iterLen sp + 4)) (g * (sp.unroll * sp.k)) := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  have hback : wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) +
      signExtend13 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))) = wordPC (sp.startPC + 7) := by
    have hlt : 4 * (sp.unroll * iterLen sp + 3) < 4096 := by
      simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse := signExtend13_neg (4 * (sp.unroll * iterLen sp + 3)) (by omega) hlt
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  induction g generalizing n s with
  | zero => omega
  | succ g ih =>
    have hun_le : sp.unroll ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos g)).trans hn
    rw [groupsTrace]
    have gr := group_run sp hsp sp.unroll 0 n (g + 1) (by omega) (by omega) hhi s st (by simpa using pc)
    have hstep : W64.Seg.Runs img s (groupTrace sp sp.unroll 0 n s >>= fun t => Pure.pure (stepGrp sp t))
        (sp.unroll * iterLen sp + 4) (sp.unroll * sp.k) := by
      have hstep' : W64.Seg.Runs img s (groupTrace sp sp.unroll 0 n s >>= fun t => Pure.pure (stepGrp sp t))
          (sp.unroll * iterLen sp + 4) (sp.unroll * sp.k + 0) := by
        have h4 : ∀ t ∈ support (groupTrace sp sp.unroll 0 n s),
            W64.Seg.Runs img t (Pure.pure (stepGrp sp t)) 4 0 := by
          intro t ht
          obtain ⟨_, pt'⟩ := group_post sp hsp sp.unroll 0 n (g + 1) (by omega) (by omega) hhi s t st (by simpa using pc) ht
          exact stepGrp_run4 sp hsp t (by simpa using pt')
        exact @W64.Seg.compose img s (groupTrace sp sp.unroll 0 n s) (sp.unroll * iterLen sp) (sp.unroll * sp.k)
          (fun t => Pure.pure (stepGrp sp t)) 4 0 gr h4
      simpa only [Nat.add_zero] using hstep'
    cases g with
    | zero =>
      simpa [groupsTrace] using hstep
    | succ g' =>
      rw [show (g' + 2) * (sp.unroll * iterLen sp + 4) = (sp.unroll * iterLen sp + 4) + (g' + 1) * (sp.unroll * iterLen sp + 4) by ring,
          show (g' + 2) * (sp.unroll * sp.k) = (sp.unroll * sp.k) + (g' + 1) * (sp.unroll * sp.k) by ring]
      have hcomp : W64.Seg.Runs img s
          ((groupTrace sp sp.unroll 0 n s >>= fun t => Pure.pure (stepGrp sp t)) >>=
            fun t2 => groupsTrace sp (g' + 1) (n - sp.unroll) t2)
          ((sp.unroll * iterLen sp + 4) + (g' + 1) * (sp.unroll * iterLen sp + 4))
          ((sp.unroll * sp.k) + (g' + 1) * (sp.unroll * sp.k)) := by
        have h2 : ∀ t ∈ support (groupTrace sp sp.unroll 0 n s),
            W64.Seg.Runs img (stepGrp sp t) (groupsTrace sp (g' + 1) (n - sp.unroll) (stepGrp sp t))
              ((g' + 1) * (sp.unroll * iterLen sp + 4)) ((g' + 1) * (sp.unroll * sp.k)) := by
          intro t ht
          obtain ⟨st', pt'⟩ := group_post sp hsp sp.unroll 0 n (g' + 2) (by omega) (by omega) hhi s t st (by simpa using pc) ht
          have hn96 : 96 ≤ n := by
            have hc := spec_cnt_256 sp hsp
            have sh := st.shape
            omega

          have hcnt : sp.cnt / sp.unroll ≤ 512 := by
            simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
            rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hg2 : g' + 1 < 2048 := by omega
          obtain ⟨hx26_sg, hx26_pre⟩ := stepGrp_sentinel sp t n st'.x26
          set t3 := beforeGrp sp t
          have hx25pre : t3.getReg .x25 = wordAddress (treeWord (n - sp.unroll)) := by
            have h := stepGrp_x25 sp hsp t n (by omega) hhi st'.x25
            unfold stepGrp at h
            rw [bne_getReg] at h
            exact h
          have hne : t3.getReg .x25 ≠ t3.getReg .x26 := by
            rw [hx25pre, hx26_pre]
            apply treeWord_addr_ne (by omega) (by have := spec_cnt_lt sp hsp; omega)
            exact (sub_group sp.unroll sp.cnt n g' (by omega) st'.shape).2
          have pt2 : (stepGrp sp t).pc = wordPC (sp.startPC + 7) := by
            have pt3 : t3.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) :=
              beforeGrp_pc sp t (by simpa using pt')
            have hcond : (t3.getReg .x25 != t3.getReg .x26) = true := by
              rw [bne_iff_ne]; exact hne
            change (execInstrBr t3 (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))).pc = _
            simp only [execInstrBr, hcond, ite_true, pc_setPC, pt3]
            exact hback
          have hreg_sg := stepGrp_reg_other sp t
          have hmem_sg := stepGrp_mem_eq sp t
          have st2 : HardLvl (stepGrp sp t) sp (n - sp.unroll) (g' + 1) :=
            ⟨⟨⟨(hreg_sg .x5 (by decide) (by decide) (by decide) (by decide)).trans st'.h0,
               (hreg_sg .x11 (by decide) (by decide) (by decide) (by decide)).trans st'.width,
               (hreg_sg .x13 (by decide) (by decide) (by decide) (by decide)).trans st'.kind,
               (hreg_sg .x9 (by decide) (by decide) (by decide) (by decide)).trans st'.heap,
               (hreg_sg .x8 (by decide) (by decide) (by decide) (by decide)).trans st'.out,
               (hreg_sg .x1 (by decide) (by decide) (by decide) (by decide)).trans st'.mask⟩,
              (hreg_sg .x14 (by decide) (by decide) (by decide) (by decide)).trans st'.x14⟩,
             stepGrp_x24 sp hsp t n (by omega) hn96 hhi st'.x24 st'.x28,
             stepGrp_x25 sp hsp t n (by omega) hhi st'.x25,
             stepGrp_x28 sp hsp t n (by omega) hn96 hhi st'.x24 st'.x28,
             (hreg_sg .x16 (by decide) (by decide) (by decide) (by decide)).trans st'.x16,
             (hreg_sg .x17 (by decide) (by decide) (by decide) (by decide)).trans st'.x17,
             (hreg_sg .x27 (by decide) (by decide) (by decide) (by decide)).trans st'.x27,
             hx26_sg,
             by exact (sub_group sp.unroll sp.cnt n g' (by omega) st'.shape).1,
             ⟨(hmem_sg 32).trans st'.pad.1, (hmem_sg 40).trans st'.pad.2.1,
              (hmem_sg 48).trans st'.pad.2.2.1, (hmem_sg 56).trans st'.pad.2.2.2⟩⟩
          exact ih (n - sp.unroll) (by omega) (by omega) (by rw [Nat.mul_add, Nat.mul_one] at hn; omega) (by omega) (stepGrp sp t) st2 pt2
        exact W64.Seg.compose hstep (by
          intro t2 ht2
          rw [mem_support_bind_iff] at ht2
          obtain ⟨t, ht, ht2eq⟩ := ht2
          rw [support_pure, Set.mem_singleton_iff] at ht2eq
          rw [ht2eq]
          exact h2 t ht)
      simpa only [bind_assoc, pure_bind] using hcomp

theorem groups_post (sp : Spec) (hsp : sp ∈ specs) (g n : Nat)
    (hg : 1 ≤ g) (hgmax : g ≤ sp.cnt / sp.unroll) (hn : sp.unroll * g ≤ n) (hhi : n < 65536) (s t : MachineState)
    (st : HardLvl s sp n g) (pc : s.pc = wordPC (sp.startPC + 7))
    (hit : t ∈ support (groupsTrace sp g n s)) :
    HardBase t ∧
    t.getReg .x24 = wordAddress (treeWord (2 * (n - sp.unroll * g))) ∧
    t.getReg .x25 = wordAddress (treeWord (n - sp.unroll * g)) ∧
    ScratchPad t sp.h ∧
    t.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 4) := by
  have hun := spec_unroll_bounds sp hsp
  have hback : wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) +
      signExtend13 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))) = wordPC (sp.startPC + 7) := by
    have hlt : 4 * (sp.unroll * iterLen sp + 3) < 4096 := by
      simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse := signExtend13_neg (4 * (sp.unroll * iterLen sp + 3)) (by omega) hlt
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  induction g generalizing n s with
  | zero => omega
  | succ g ih =>
    have hun_le : sp.unroll ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos g)).trans hn
    rw [groupsTrace, mem_support_bind_iff] at hit
    obtain ⟨u, hu, htail⟩ := hit
    obtain ⟨su, pu⟩ := group_post sp hsp sp.unroll 0 n (g + 1) (by omega) (by omega) hhi s u st (by simpa using pc) hu
    have hn96 : 96 ≤ n := by
      have hc := spec_cnt_256 sp hsp
      have sh := st.shape
      omega

    have hcnt : sp.cnt / sp.unroll ≤ 512 := by
      simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨hx26_sg, hx26_pre⟩ := stepGrp_sentinel sp u n su.x26
    have hreg_sg := stepGrp_reg_other sp u
    have hmem_sg := stepGrp_mem_eq sp u
    set u3 := beforeGrp sp u
    have pu3 : u3.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) :=
      beforeGrp_pc sp u (by simpa using pu)
    have hx25pre : u3.getReg .x25 = wordAddress (treeWord (n - sp.unroll)) := by
      have h := stepGrp_x25 sp hsp u n (by omega) hhi su.x25
      unfold stepGrp at h
      rw [bne_getReg] at h
      exact h
    cases g with
    | zero =>
      have htu : t = stepGrp sp u := by
        rw [groupsTrace, support_pure, Set.mem_singleton_iff] at htail; exact htail
      rw [htu]
      have hz : u3.getReg .x25 = u3.getReg .x26 := by
        rw [hx25pre, hx26_pre]
        have sh := su.shape
        congr 2
        omega
      refine ⟨⟨⟨(hreg_sg .x5 (by decide) (by decide) (by decide) (by decide)).trans su.h0,
                (hreg_sg .x11 (by decide) (by decide) (by decide) (by decide)).trans su.width,
                (hreg_sg .x13 (by decide) (by decide) (by decide) (by decide)).trans su.kind,
                (hreg_sg .x9 (by decide) (by decide) (by decide) (by decide)).trans su.heap,
                (hreg_sg .x8 (by decide) (by decide) (by decide) (by decide)).trans su.out,
                (hreg_sg .x1 (by decide) (by decide) (by decide) (by decide)).trans su.mask⟩,
               (hreg_sg .x14 (by decide) (by decide) (by decide) (by decide)).trans su.x14⟩,
              by simpa only [Nat.zero_add, Nat.mul_one] using stepGrp_x24 sp hsp u n (by omega) hn96 hhi su.x24 su.x28,
              by simpa only [Nat.zero_add, Nat.mul_one] using stepGrp_x25 sp hsp u n (by omega) hhi su.x25,
              ⟨(hmem_sg 32).trans su.pad.1, (hmem_sg 40).trans su.pad.2.1,
               (hmem_sg 48).trans su.pad.2.2.1, (hmem_sg 56).trans su.pad.2.2.2⟩, ?_⟩
      have hcond : (u3.getReg .x25 != u3.getReg .x26) = false := by
        rw [hz, bne_self_eq_false]
      change (execInstrBr u3 (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))).pc = _
      simp only [execInstrBr, hcond, Bool.false_eq_true, ite_false, pc_setPC, pu3, wordPC_add4]
    | succ g' =>
      have hne : u3.getReg .x25 ≠ u3.getReg .x26 := by
        rw [hx25pre, hx26_pre]
        apply treeWord_addr_ne (by omega) (by have := spec_cnt_lt sp hsp; omega)
        exact (sub_group sp.unroll sp.cnt n g' (by omega) su.shape).2
      have pt2 : (stepGrp sp u).pc = wordPC (sp.startPC + 7) := by
        have hcond : (u3.getReg .x25 != u3.getReg .x26) = true := by
          rw [bne_iff_ne]; exact hne
        change (execInstrBr u3 (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))).pc = _
        simp only [execInstrBr, hcond, ite_true, pc_setPC, pu3]
        exact hback
      have st2 : HardLvl (stepGrp sp u) sp (n - sp.unroll) (g' + 1) :=
        ⟨⟨⟨(hreg_sg .x5 (by decide) (by decide) (by decide) (by decide)).trans su.h0,
           (hreg_sg .x11 (by decide) (by decide) (by decide) (by decide)).trans su.width,
           (hreg_sg .x13 (by decide) (by decide) (by decide) (by decide)).trans su.kind,
           (hreg_sg .x9 (by decide) (by decide) (by decide) (by decide)).trans su.heap,
           (hreg_sg .x8 (by decide) (by decide) (by decide) (by decide)).trans su.out,
           (hreg_sg .x1 (by decide) (by decide) (by decide) (by decide)).trans su.mask⟩,
          (hreg_sg .x14 (by decide) (by decide) (by decide) (by decide)).trans su.x14⟩,
         stepGrp_x24 sp hsp u n (by omega) hn96 hhi su.x24 su.x28,
         stepGrp_x25 sp hsp u n (by omega) hhi su.x25,
         stepGrp_x28 sp hsp u n (by omega) hn96 hhi su.x24 su.x28,
         (hreg_sg .x16 (by decide) (by decide) (by decide) (by decide)).trans su.x16,
         (hreg_sg .x17 (by decide) (by decide) (by decide) (by decide)).trans su.x17,
         (hreg_sg .x27 (by decide) (by decide) (by decide) (by decide)).trans su.x27,
         hx26_sg,
         by exact (sub_group sp.unroll sp.cnt n g' (by omega) su.shape).1,
         ⟨(hmem_sg 32).trans su.pad.1, (hmem_sg 40).trans su.pad.2.1,
          (hmem_sg 48).trans su.pad.2.2.1, (hmem_sg 56).trans su.pad.2.2.2⟩⟩
      have hsub_eq : n - sp.unroll - sp.unroll * (g' + 1) = n - sp.unroll * (g' + 2) := by
        rw [show sp.unroll * (g' + 2) = sp.unroll + sp.unroll * (g' + 1) by ring]; omega
      simpa [hsub_eq] using
        ih (n - sp.unroll) (by omega) (by omega) (by rw [show sp.unroll * (g' + 2) = sp.unroll + sp.unroll * (g' + 1) by ring] at hn; omega) (by omega) (stepGrp sp u) st2 pt2 htail

def levelTrace (sp : Spec) (s : MachineState) : W64.Seg.Trace :=
  groupsTrace sp (sp.cnt / sp.unroll) (2 * sp.cnt - 1) (afterSetup sp s)

def fixedLevel (o : Oracle) (sp : Spec) (s : MachineState) : MachineState :=
  fixedGroups o sp (sp.cnt / sp.unroll) (2 * sp.cnt - 1) (afterSetup sp s)

theorem counted_level (o : Oracle) (sp : Spec) (hsp : sp ∈ specs) (s : MachineState) :
    o.run (levelTrace sp s) = Pure.pure (fixedLevel o sp s, levelCalls sp) := by
  have props := spec_props sp hsp
  rw [levelTrace, counted_groups o sp hsp, fixedLevel]
  congr 1; unfold levelCalls
  have hmul : sp.cnt / sp.unroll * (sp.unroll * sp.k) = sp.cnt * sp.k := by
    rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)]
  rw [hmul]

theorem hard_level_run (sp : Spec) (hsp : sp ∈ specs) (s : MachineState)
    (rb : HardBase s)
    (hx24 : s.getReg .x24 = wordAddress (treeWord (2 * (2 * sp.cnt - 1))))
    (hx25 : s.getReg .x25 = wordAddress (treeWord (2 * sp.cnt - 1)))
    (hz : s.getMem 32 = 0 ∧ s.getMem 40 = 0 ∧ s.getMem 48 = 0 ∧
      ∃ t0 : BitVec 16, s.getMem 56 = t0 ++ (0 : BitVec 48))
    (pc : s.pc = wordPC sp.startPC) :
    W64.Seg.Runs img s (levelTrace sp s) (levelSteps sp) (levelCalls sp) := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  obtain ⟨hr, hlvl, hp, _⟩ := hard_setup_run sp hsp s (2 * sp.cnt - 1) rfl rb hx24 hx25 hz pc
  have hdiv_pos : 1 ≤ sp.cnt / sp.unroll := Nat.div_pos props.2.2.2.2.2.2.2.1 (by omega)
  have hmul_cnt : sp.unroll * (sp.cnt / sp.unroll) = sp.cnt :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)
  have hgr := groups_run sp hsp (sp.cnt / sp.unroll) (2 * sp.cnt - 1)
    hdiv_pos (le_refl _)
    (by omega)
    (by rw [props.2.2.2.2.2.2.1]; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.2.1; omega)
    (afterSetup sp s) hlvl hp
  have hcalls : sp.cnt / sp.unroll * (sp.unroll * sp.k) = levelCalls sp := by
    unfold levelCalls; rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)]
  rw [← hcalls]; unfold levelSteps levelTrace
  simpa only [Nat.zero_add] using seq_runs hr hgr

def levelsTrace : List Spec → MachineState → W64.Seg.Trace
  | [], s => Pure.pure s
  | sp :: rest, s => levelTrace sp s >>= levelsTrace rest

def fixedLevels (o : Oracle) : List Spec → MachineState → MachineState
  | [], s => s
  | sp :: rest, s => fixedLevels o rest (fixedLevel o sp s)

def afterEpi (s : MachineState) : MachineState := epiInstrs.foldl execInstrBr s

def hardAllTrace (s : MachineState) : W64.Seg.Trace := do
  let t ← levelsTrace specs (afterInit s)
  return afterEpi t

def fixedHardAll (o : Oracle) (s : MachineState) : MachineState :=
  afterEpi (fixedLevels o specs (afterInit s))

theorem counted_hardAll (o : Oracle) (s : MachineState) :
    o.run (hardAllTrace s) = Pure.pure (fixedHardAll o s, totalCalls) := by
  have aux : ∀ ls, (∀ sp ∈ ls, sp ∈ specs) → ∀ x,
      o.run (levelsTrace ls x) = Pure.pure (fixedLevels o ls x, (ls.map levelCalls).sum) := by
    intro ls hls x
    induction ls generalizing x with
    | nil => rw [levelsTrace, fixedLevels, List.map_nil, List.sum_nil]; exact oracle_run_pure o x
    | cons sp rest ih =>
      rw [levelsTrace, oracle_run_bind, counted_level o sp (hls sp (by simp)), pure_bind]; dsimp only
      rw [ih (fun q hq => hls q (by simp [hq])), pure_bind, fixedLevels, List.map_cons, List.sum_cons]
  rw [hardAllTrace, oracle_run_bind, aux specs (fun _ h => h), pure_bind]; dsimp only
  simp only [oracle_run_pure, pure_bind, fixedHardAll, totalCalls, Nat.add_zero]

private theorem run_levels_aux (ls : List Spec) (hls : ∀ sp ∈ ls, sp ∈ specs)
    (adj : ∀ i (hi : i + 1 < ls.length),
      (ls[i]'(by omega)).startPC + 7 + (ls[i]'(by omega)).unroll * iterLen (ls[i]'(by omega)) + 4 = (ls[i+1]'hi).startPC ∧
      (ls[i]'(by omega)).cnt - 1 = 2 * (ls[i+1]'hi).cnt - 1)
    (s : MachineState) (rb : HardBase s)
    (hz : s.getMem 32 = 0 ∧ s.getMem 40 = 0 ∧ s.getMem 48 = 0 ∧
      ∃ t0 : BitVec 16, s.getMem 56 = t0 ++ (0 : BitVec 48))
    (hcur : match ls with
      | [] => True
      | sp :: _ => s.getReg .x24 = wordAddress (treeWord (2 * (2 * sp.cnt - 1))) ∧
                   s.getReg .x25 = wordAddress (treeWord (2 * sp.cnt - 1)) ∧
                   s.pc = wordPC sp.startPC) :
    W64.Seg.Runs img s (levelsTrace ls s) ((ls.map levelSteps).sum) ((ls.map levelCalls).sum) := by
  induction ls generalizing s with
  | nil => simp [levelsTrace, W64.Seg.Runs, Execution.charge]
  | cons sp rest ih =>
    obtain ⟨hx24, hx25, hpc⟩ := hcur
    have hsp := hls sp (by simp)
    have props := spec_props sp hsp
    have hun := spec_unroll_bounds sp hsp
    have hl := hard_level_run sp hsp s rb hx24 hx25 hz hpc
    rw [levelsTrace, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    apply W64.Seg.compose hl
    intro t ht
    have hs_out := hard_setup_run sp hsp s (2 * sp.cnt - 1) rfl rb hx24 hx25 hz hpc
    have hdiv_pos : 1 ≤ sp.cnt / sp.unroll := Nat.div_pos props.2.2.2.2.2.2.2.1 (by omega)
    have hmul_cnt : sp.unroll * (sp.cnt / sp.unroll) = sp.cnt :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)
    have hpos := groups_post sp hsp (sp.cnt / sp.unroll) (2 * sp.cnt - 1)
      hdiv_pos (le_refl _) (by omega)
      (by rw [props.2.2.2.2.2.2.1]; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.2.1; omega)
      (afterSetup sp s) t hs_out.2.1 hs_out.2.2.1 ht
    have hsub : 2 * sp.cnt - 1 - sp.unroll * (sp.cnt / sp.unroll) = sp.cnt - 1 := by omega
    refine ih (fun q hq => hls q (by simp [hq]))
      (fun i hi => adj (i + 1) (by simp at hi ⊢; omega))
      t hpos.1 ⟨hpos.2.2.2.1.1, hpos.2.2.2.1.2.1, hpos.2.2.2.1.2.2.1, contTag sp.h, hpos.2.2.2.1.2.2.2⟩ ?_
    cases rest with
    | nil => trivial
    | cons sp2 rest2 =>
      have ⟨hepc, hecnt⟩ := adj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hepc hecnt
      exact ⟨by rw [hpos.2.1, hsub, hecnt], by rw [hpos.2.2.1, hsub, hecnt], by rw [hpos.2.2.2.2, hepc]⟩

private theorem post_levels_aux (ls : List Spec) (hls : ∀ sp ∈ ls, sp ∈ specs)
    (adj : ∀ i (hi : i + 1 < ls.length),
      (ls[i]'(by omega)).startPC + 7 + (ls[i]'(by omega)).unroll * iterLen (ls[i]'(by omega)) + 4 = (ls[i+1]'hi).startPC ∧
      (ls[i]'(by omega)).cnt - 1 = 2 * (ls[i+1]'hi).cnt - 1)
    (s t : MachineState) (rb : HardBase s)
    (hz : s.getMem 32 = 0 ∧ s.getMem 40 = 0 ∧ s.getMem 48 = 0 ∧
      ∃ t0 : BitVec 16, s.getMem 56 = t0 ++ (0 : BitVec 48))
    (hcur : match ls with
      | [] => True
      | sp :: _ => s.getReg .x24 = wordAddress (treeWord (2 * (2 * sp.cnt - 1))) ∧
                   s.getReg .x25 = wordAddress (treeWord (2 * sp.cnt - 1)) ∧
                   s.pc = wordPC sp.startPC)
    (hit : t ∈ support (levelsTrace ls s)) :
    HardBase t ∧
    match ls.getLast? with
    | none => t = s
    | some sp => t.getReg .x24 = wordAddress (treeWord (2 * (sp.cnt - 1))) ∧
                 t.getReg .x25 = wordAddress (treeWord (sp.cnt - 1)) ∧
                 t.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 4) := by
  induction ls generalizing s with
  | nil =>
    simp only [levelsTrace, support_pure, Set.mem_singleton_iff] at hit; subst t
    exact ⟨rb, rfl⟩
  | cons sp rest ih =>
    rw [levelsTrace, mem_support_bind_iff] at hit
    obtain ⟨u, hu, htail⟩ := hit
    obtain ⟨hx24, hx25, hpc⟩ := hcur
    have hsp := hls sp (by simp)
    have props := spec_props sp hsp
    have hun := spec_unroll_bounds sp hsp
    have hs_out := hard_setup_run sp hsp s (2 * sp.cnt - 1) rfl rb hx24 hx25 hz hpc
    have hdiv_pos : 1 ≤ sp.cnt / sp.unroll := Nat.div_pos props.2.2.2.2.2.2.2.1 (by omega)
    have hmul_cnt : sp.unroll * (sp.cnt / sp.unroll) = sp.cnt :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)
    have hpos := groups_post sp hsp (sp.cnt / sp.unroll) (2 * sp.cnt - 1)
      hdiv_pos (le_refl _) (by omega)
      (by rw [props.2.2.2.2.2.2.1]; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.2.1; omega)
      (afterSetup sp s) u hs_out.2.1 hs_out.2.2.1 hu
    have hsub : 2 * sp.cnt - 1 - sp.unroll * (sp.cnt / sp.unroll) = sp.cnt - 1 := by omega
    cases rest with
    | nil =>
      simp only [levelsTrace, support_pure, Set.mem_singleton_iff] at htail; subst t
      simp only [List.getLast?_singleton, List.getLast_singleton]
      exact ⟨hpos.1, by simpa only [hsub] using hpos.2.1, by simpa only [hsub] using hpos.2.2.1, hpos.2.2.2.2⟩
    | cons sp2 rest2 =>
      have ⟨hepc, hecnt⟩ := adj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hepc hecnt
      exact ih (fun q hq => hls q (by simp [hq]))
        (fun i hi => adj (i + 1) (by simp at hi ⊢; omega))
        u hpos.1 ⟨hpos.2.2.2.1.1, hpos.2.2.2.1.2.1, hpos.2.2.2.1.2.2.1, contTag sp.h, hpos.2.2.2.1.2.2.2⟩
        ⟨by rw [hpos.2.1, hsub, hecnt], by rw [hpos.2.2.1, hsub, hecnt], by rw [hpos.2.2.2.2, hepc]⟩ htail

theorem hard_epi_run (s : MachineState) (pc : s.pc = wordPC 223378) :
    W64.Seg.Runs img s (Pure.pure (afterEpi s)) 3 0 := by
  have f (j : Nat) (hj : j < 3) (x : MachineState) (hx : x.pc = wordPC (223378 + j)) :=
    fetch_from_slice 223378 j hardEpiWords epiInstrs epi_code_eq epi_dec hj (by omega) x hx
  have r0 := step1 (by simpa [epiInstrs] using f 0 (by decide) s (by simpa using pc)) (ord_step trivial rfl)
  set s1 := execInstrBr s (.ADDI .x10 .x24 0)
  have p1 : s1.pc = wordPC 223379 := by rw [ord_pc_add trivial, pc, wordPC_add4]
  have r1 := step1 (by simpa [epiInstrs] using f 1 (by decide) s1 p1) (ord_step trivial rfl)
  set s2 := execInstrBr s1 (.ADDI .x12 .x25 0)
  have p2 : s2.pc = wordPC 223380 := by rw [ord_pc_add trivial, p1, wordPC_add4]
  have r2 := step1 (by simpa [epiInstrs] using f 2 (by decide) s2 p2) (ord_step trivial rfl)
  unfold afterEpi epiInstrs; simp only [List.foldl_cons, List.foldl_nil]
  exact seq_runs r0 (seq_runs r1 r2)

private theorem specs_adj_fin : ∀ i : Fin 6,
    (specs[i.val]'(by simp [specs]; omega)).startPC + 7 + (specs[i.val]'(by simp [specs]; omega)).unroll * iterLen (specs[i.val]'(by simp [specs]; omega)) + 4 =
      (specs[i.val + 1]'(by simp [specs]; omega)).startPC ∧
    (specs[i.val]'(by simp [specs]; omega)).cnt - 1 = 2 * (specs[i.val + 1]'(by simp [specs]; omega)).cnt - 1 := by
  decide

private theorem specs_adj : ∀ i (hi : i + 1 < specs.length),
    (specs[i]'(by omega)).startPC + 7 + (specs[i]'(by omega)).unroll * iterLen (specs[i]'(by omega)) + 4 = (specs[i+1]'hi).startPC ∧
    (specs[i]'(by omega)).cnt - 1 = 2 * (specs[i+1]'hi).cnt - 1 :=
  fun i hi => specs_adj_fin ⟨i, by simp [specs] at hi; omega⟩

theorem hard_all_run (s : MachineState) (rb : BaseRegs s) (cur : Cursor s 32767)
    (pc : s.pc = wordPC 218238) :
    W64.Seg.Runs img s (hardAllTrace s) totalSteps totalCalls := by
  have hi := hard_init_run s pc
  have hst := afterInit_state s rb cur pc
  have hl := run_levels_aux specs (fun _ h => h) specs_adj (afterInit s) hst.1
    ⟨hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, 0, by simpa using hst.2.2.2.2.2.2.1⟩
    ⟨by simpa [specs] using hst.2.1, by simpa [specs] using hst.2.2.1, hst.2.2.2.2.2.2.2.2⟩
  unfold hardAllTrace totalSteps totalCalls
  have hcomp := W64.Seg.compose (next := fun t => Pure.pure (afterEpi t)) hl (fun t ht => by
    have hp := post_levels_aux specs (fun _ h => h) specs_adj (afterInit s) t hst.1
      ⟨hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, 0, by simpa using hst.2.2.2.2.2.2.1⟩
      ⟨by simpa [specs] using hst.2.1, by simpa [specs] using hst.2.2.1, hst.2.2.2.2.2.2.2.2⟩ ht
    have hpc_epi : t.pc = wordPC 223378 := by
      rw [hp.2.2.2]; exact congrArg wordPC (by decide)
    exact hard_epi_run t hpc_epi)
  rw [show 7 + (specs.map levelSteps).sum + 3 = 7 + ((specs.map levelSteps).sum + 3) by omega]
  simpa only [Nat.zero_add, Nat.add_zero, pure_bind] using seq_runs hi hcomp

theorem hard_all_post (s t : MachineState) (rb : BaseRegs s) (cur : Cursor s 32767)
    (pc : s.pc = wordPC 218238) (hit : t ∈ support (hardAllTrace s)) :
    BaseRegs t ∧ Cursor t 255 ∧ t.pc = wordPC 259722 := by
  rw [hardAllTrace, mem_support_bind_iff] at hit
  obtain ⟨u, hu, rfl⟩ := hit
  have hst := afterInit_state s rb cur pc
  have hp := post_levels_aux specs (fun _ h => h) specs_adj (afterInit s) u hst.1
    ⟨hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, 0, by simpa using hst.2.2.2.2.2.2.1⟩
    ⟨by simpa [specs] using hst.2.1, by simpa [specs] using hst.2.2.1, hst.2.2.2.2.2.2.2.2⟩ hu
  have hlast : specs.getLast? = some ⟨8, 256, 24, 229, ⟨0, by decide⟩, 16, 222855, 0x001f⟩ := by decide
  rw [hlast] at hp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.h0]
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.width]
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.kind]
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.heap]
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.out]
  · simp [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hp.1.mask]
  · simpa [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, signExtend12] using hp.2.1
  · simpa [afterEpi, epiInstrs, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, signExtend12] using hp.2.2.1
  · simp only [afterEpi, epiInstrs, List.foldl_cons, List.foldl_nil, execInstrBr,
      pc_setPC, pc_setReg, hp.2.2.2]
    exact (by decide : wordPC (222855 + 7 + 16 * iterLen ⟨8, 256, 24, 229, ⟨0, by decide⟩, 16, 222855, 0x001f⟩ + 4) + 4#64 + 4#64 +
      signExtend21 (BitVec.ofNat 21 (4 * (259722 - 223380))) = wordPC 259722)

/-! ### Content proof (`c7Heap` + `HardMem` + `hard_all_content`) -/

noncomputable def c7Heap (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Nat) : BitVec 256 :=
  if h15 : 2^15 ≤ j then QuartetCommit.physicalHeap o msg salts j
  else if h8 : 2^8 ≤ j then
    let d := Nat.log2 j
    let hh : H := ⟨d - 8, by
      have hge : 8 ≤ d := by
        by_contra hc
        have : j < 2^(d + 1) := Nat.lt_log2_self
        have : 2^(d + 1) ≤ 2^8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlt : d ≤ 14 := by
        by_contra hc
        have : 2^15 ≤ j := (Nat.pow_le_pow_right (by norm_num) (show 15 ≤ d by omega)).trans
          (Nat.log2_self_le (by omega : j ≠ 0))
        omega
      omega⟩
    hardParent o.compression hh j (c7Heap o msg salts (2 * j)) (c7Heap o msg salts (2 * j + 1))
  else if h1 : 1 ≤ j then
    pad238 (o.compression (c7Heap o msg salts (2 * j + 1) ++ c7Heap o msg salts (2 * j)))
  else 0
termination_by 2^15 - j
decreasing_by
  all_goals omega

theorem c7Heap_ge15 (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Nat) (h : 2^15 ≤ j) :
    c7Heap o msg salts j = QuartetCommit.physicalHeap o msg salts j := by
  rw [c7Heap, dif_pos h]

theorem c7Heap_hard (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (sp : Spec) (hsp : sp ∈ specs)
    (j : Nat) (hlo : sp.cnt ≤ j) (hhi : j < 2 * sp.cnt) :
    c7Heap o msg salts j =
      hardParent o.compression sp.h j (c7Heap o msg salts (2 * j)) (c7Heap o msg salts (2 * j + 1)) := by
  have props := spec_props sp hsp
  have hd_eq : Nat.log2 j = sp.d := by
    rw [props.2.2.2.2.2.2.1] at hlo hhi
    exact (Nat.log2_eq_iff (by omega)).2 ⟨hlo, by rw [Nat.pow_succ, Nat.mul_comm]; exact hhi⟩
  have h15 : ¬ 2^15 ≤ j := by
    rw [props.2.2.2.2.2.2.1] at hhi
    have : 2 * 2^sp.d ≤ 2^15 := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h8 : 2^8 ≤ j := by
    rw [props.2.2.2.2.2.2.1] at hlo
    exact (Nat.pow_le_pow_right (by norm_num) props.2.2.2.2.2.2.2.2.2.1).trans hlo
  rw [c7Heap, dif_neg h15, dif_pos h8]
  have hhlt : Nat.log2 j - 8 < 7 := by
    rw [hd_eq]; have := props.2.2.2.2.2.2.2.2.2.2.2.1; have := sp.h.isLt; omega
  have hh_eq : (⟨Nat.log2 j - 8, hhlt⟩ : H) = sp.h := by
    apply Fin.ext; simp [hd_eq, props.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [hh_eq]

theorem c7Heap_lt8 (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Nat) (h1 : 1 ≤ j) (h8 : j < 2^8) :
    c7Heap o msg salts j = pad238 (o.compression (c7Heap o msg salts (2 * j + 1) ++ c7Heap o msg salts (2 * j))) := by
  rw [c7Heap, dif_neg (by omega), dif_neg (by omega), dif_pos h1]

theorem c7Heap_canonical (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Nat)
    (hlo : 2^8 ≤ j) (hhi : j < 2^16) :
    Rows.Canonical (c7Heap o msg salts j) := by
  by_cases h15 : 2^15 ≤ j
  · rw [c7Heap_ge15 o msg salts j h15]
    apply Rows.canonical_of_lt
    unfold swapW23
    have h := QuartetCommit.physical_heap_238 o msg salts j (by omega) (by omega)
    have hlt : (pad238 (o.compression (QuartetCommit.physicalHeap o msg salts (2*j+1) ++ QuartetCommit.physicalHeap o msg salts (2*j)))).toNat < 2^238 := by
      simp only [pad238, BitVec.toNat_append, BitVec.extractLsb'_toNat,
        show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero]
      exact Nat.mod_lt _ (by decide : 0 < 2^238)
    exact h ▸ hlt
  · have hj32 : j < 32768 := by change ¬ 32768 ≤ j at h15; omega
    have hspec : ∃ sp ∈ specs, sp.cnt ≤ j ∧ j < 2 * sp.cnt := by
      by_cases c14 : 16384 ≤ j
      · exact ⟨⟨14, 16384, 3, 235, ⟨6, by decide⟩, 64, 218245, 0x07ff⟩, by simp [specs], c14, by dsimp only; omega⟩
      · by_cases c13 : 8192 ≤ j
        · exact ⟨⟨13, 8192, 3, 235, ⟨5, by decide⟩, 64, 218960, 0x07ff⟩, by simp [specs], c13, by dsimp only; omega⟩
        · by_cases c12 : 4096 ≤ j
          · exact ⟨⟨12, 4096, 6, 233, ⟨4, by decide⟩, 64, 219675, 0x01ff⟩, by simp [specs], c12, by dsimp only; omega⟩
          · by_cases c11 : 2048 ≤ j
            · exact ⟨⟨11, 2048, 12, 231, ⟨3, by decide⟩, 32, 220582, 0x007f⟩, by simp [specs], c11, by dsimp only; omega⟩
            · by_cases c10 : 1024 ≤ j
              · exact ⟨⟨10, 1024, 17, 230, ⟨2, by decide⟩, 32, 221233, 0x003f⟩, by simp [specs], c10, by dsimp only; omega⟩
              · by_cases c9 : 512 ≤ j
                · exact ⟨⟨9, 512, 17, 230, ⟨1, by decide⟩, 32, 222044, 0x003f⟩, by simp [specs], c9, by dsimp only; omega⟩
                · exact ⟨⟨8, 256, 24, 229, ⟨0, by decide⟩, 16, 222855, 0x001f⟩, by simp [specs], by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨sp, hsp, hlo', hhi'⟩ := hspec
    rw [c7Heap_hard o msg salts sp hsp j hlo' hhi']
    exact hardParent_canonical ..

structure HardMem (heap : Nat → BitVec 256) (before : Memory) (n : Nat) (s : MachineState) : Prop where
  fresh : ∀ j, n < j → j ≤ 2 * n + 1 → j < 2^16 → nodeDigest s j = heap j
  c238_ok : ∀ j, n < j → j < 2^16 → Rows.c238 (nodeDigest s j) = Rows.c238 (heap j)
  lanes : ∀ j, 2^16 ≤ j → j < 2^17 → nodeDigest s j = heap j
  high : ∀ w, 537133572 ≤ w → w < 2^33 → memoryView s w = before w

private theorem c238_of_set_top16 (s : MachineState) (j : Nat) (v : BitVec 16) (hj : j < 2^24) :
    Rows.c238 (nodeDigest (s.setHalfword (BitVec.ofNat 64 (8 * treeWord j + 30)) v) j) =
      Rows.c238 (nodeDigest s j) := by
  let base := 8 * treeWord j
  have al : base % 8 = 0 := by unfold base treeWord; omega
  have hfit : base + 30 + 2 ≤ 2^64 := by unfold base treeWord; omega
  have hlow (k : Nat) (hk : k < 3) :
      (s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 (base + 8 * k)) =
        s.getMem (BitVec.ofNat 64 (base + 8 * k)) :=
    setHalfword_dword_ne s (base + 30) v _ (by omega) hfit (by
      intro eq; have hv := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega)
  have h3 : (s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 (base + 24)) =
      v ++ (s.getMem (BitVec.ofNat 64 (base + 24))).extractLsb' 0 48 := by
    simpa [show base + 30 - 6 = base + 24 by omega] using
      setHalfword_dword_eq s (base + 30) v (by omega) hfit
  unfold Rows.c238 swapW23 nodeDigest
  rw [read_digest_words _ base al, read_digest_words _ base al]
  change BitVec.extractLsb' 0 238
    ((s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 (base + 24)) ++
     (s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 (base + 16)) ++
     (s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 (base + 8)) ++
     (s.setHalfword (BitVec.ofNat 64 (base + 30)) v).getMem (BitVec.ofNat 64 base)) = _
  rw [show base = base + 8 * 0 by omega, show base + 8 = base + 8 * 1 by omega, show base + 16 = base + 8 * 2 by omega]
  rw [hlow 0 (by decide), hlow 1 (by decide), hlow 2 (by decide),
    show base + 8 * 0 = base by omega, show base + 8 * 1 = base + 8 by omega,
    show base + 8 * 2 = base + 16 by omega, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_append]
  by_cases h1 : i < 64
  · simp only [h1, ite_true]
  · by_cases h2 : i < 128
    · simp only [h1, show i - 64 < 64 by omega, ite_false, ite_true]
    · by_cases h3' : i < 192
      · simp only [h1, show ¬ i - 64 < 64 by omega, show i - 64 - 64 < 64 by omega, ite_false, ite_true]
      · simp only [h1, show ¬ i - 64 < 64 by omega, show ¬ i - 64 - 64 < 64 by omega,
          show i - 64 - 64 - 64 < 48 by omega, decide_true, Bool.true_and, ite_false, ite_true]

private theorem top16_digest_eq (tag : BitVec 16) (w0 w1 w2 w3 : BitVec 64) :
    ((tag ++ w3.extractLsb' 0 48) ++ w2 ++ w1 ++ w0) =
      tag ++ (w3 ++ w2 ++ w1 ++ w0).extractLsb' 0 240 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h1 : i < 64
  · rw [ite_eq_left h1, ite_eq_left (show i < 240 by omega), ite_eq_left h1]
    simp [show i < 240 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : i < 128
    · rw [ite_eq_left (show i - 64 < 64 by omega), ite_eq_left (show i < 240 by omega),
          ite_eq_right h1, ite_eq_left (show i - 64 < 64 by omega)]
      simp [show i < 240 by omega]
    · rw [ite_eq_right (show ¬ i - 64 < 64 by omega)]
      by_cases h3 : i < 192
      · rw [ite_eq_left (show i - 64 - 64 < 64 by omega), ite_eq_left (show i < 240 by omega),
            ite_eq_right h1, ite_eq_right (show ¬ i - 64 < 64 by omega),
            ite_eq_left (show i - 64 - 64 < 64 by omega)]
        simp [show i < 240 by omega]
      · rw [ite_eq_right (show ¬ i - 64 - 64 < 64 by omega)]
        by_cases h4 : i < 240
        · rw [ite_eq_left (show i - 64 - 64 - 64 < 48 by omega), ite_eq_left h4,
              ite_eq_right h1, ite_eq_right (show ¬ i - 64 < 64 by omega),
              ite_eq_right (show ¬ i - 64 - 64 < 64 by omega)]
          simp [h4, show i - 64 - 64 - 64 < 48 by omega]
        · rw [ite_eq_right (show ¬ i - 64 - 64 - 64 < 48 by omega), ite_eq_right h4,
              show i - 64 - 64 - 64 - 48 = i - 240 by omega]

private theorem first_eq_tagged_pair (h : H) (l r : BitVec 256)
    (cl : Rows.Canonical l) (cr : Rows.Canonical r) :
    (GradedParent.C2.T.firstTag h ++ r.extractLsb' 0 240) ++ l =
      Rows.hardKey h 0 (Rows.c238 l) (Rows.c238 r) := by
  have hl : l = (0 : BitVec 18) ++ Rows.c238 l := by simpa [Rows.Canonical, swapW23] using cl.symm
  have hr : r = (0 : BitVec 18) ++ Rows.c238 r := by simpa [Rows.Canonical, swapW23] using cr.symm
  rw [Rows.hardKey, ite_eq_left (by decide), first, swapW23, swapW23]
  nth_rw 1 [hl]
  nth_rw 1 [hr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h256 : i < 256
  · simp [h256]
  · by_cases h494 : i < 494
    · simp [h256, show i - 256 < 240 by omega, show i - 256 < 238 by omega]
    · by_cases h496 : i < 496
      · simp only [h256, show i - 256 < 240 by omega, show ¬ i - 256 < 238 by omega,
          show i - 256 - 238 < 2 by omega, decide_true, decide_false, Bool.true_and, Bool.false_and,
          ite_true, ite_false, Nat.zero_add]
        rfl
      · simp [h256, show ¬ i - 256 < 240 by omega, show ¬ i - 256 < 238 by omega,
              show ¬ i - 256 - 238 < 2 by omega, show i - 256 - 240 = i - 256 - 238 - 2 by omega]

attribute [local semireducible] iterTrace fixedIter in
theorem fixedIter_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (sp : Spec) (hsp : sp ∈ specs) (u nb rem : Nat)
    (hu : u < sp.unroll) (hlo : sp.cnt ≤ nb - u) (hhi : nb < 2 * sp.cnt) (s : MachineState)
    (st : HardLvl s sp nb rem)
    (hm : HardMem (c7Heap o msg salts) before (nb - u) s) :
    HardMem (c7Heap o msg salts) before (nb - u - 1) (fixedIter o sp u nb s) := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  have hu64 : u < 64 := by omega
  let n := nb - u
  have hnhi : n < 2 * sp.cnt := by unfold n; omega
  have hnb65 : nb < 65536 := by
    rw [props.2.2.2.2.2.2.1] at hhi
    have : 2 * 2^sp.d ≤ 2^15 := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlt16 : 2 * n + 1 < 2^16 := by
    rw [props.2.2.2.2.2.2.1] at hnhi
    have : 2 * (2 * 2^sp.d) ≤ 2^16 := by rw [← Nat.pow_succ', ← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_pos : 0 < n := by rw [props.2.2.2.2.2.2.1] at hlo; have := Nat.pos_of_ne_zero (by positivity : 2^sp.d ≠ 0); omega
  have hle_u : u ≤ nb := by omega
  let heap := c7Heap o msg salts
  let s1 := execInstrBr (execInstrBr (execInstrBr s
    (.SH (if u < 32 then Reg.x24 else Reg.x28) .x16 (BitVec.ofNat 12 (srcShTagImm u))))
    (.ADDI .x10 (if u < 32 then Reg.x24 else Reg.x28) (BitVec.ofNat 12 (srcSrcImm u))))
    (.ADDI .x12 .x14 0)
  have hbase_eq : 8 * treeWord (2 * n) + 62 = 8 * treeWord (2 * n + 1) + 30 := by unfold treeWord; omega
  have htag_tr : (s.getReg .x16).truncate 16 = GradedParent.C2.T.firstTag sp.h := by
    rw [st.x16, GradedParent.C2.T.firstTag]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hs1_mem (q : Word) : s1.getMem q = (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (GradedParent.C2.T.firstTag sp.h)).getMem q := by
    simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    by_cases h32 : u < 32
    · simp only [h32, ite_true, st.x24]
      have haddr := x24_shTag_addr nb u (by omega) hle_u hnb65
      change (s.setHalfword (wordAddress (treeWord (2 * nb)) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u))) _).getMem q = _
      simp only [srcShTagImm, h32, ite_true, immShTag] at haddr ⊢
      rw [haddr, show nb - u = n from rfl, hbase_eq, htag_tr]
    · simp only [h32, ite_false, st.x28]
      have haddr := x28_shTag_addr nb u hu64 (by omega) hle_u hnb65
      change (s.setHalfword (wordAddress (treeWord (2 * (nb - 32))) + signExtend12 (BitVec.ofNat 12 (srcShTagImm u))) _).getMem q = _
      rw [haddr, show nb - u = n from rfl, hbase_eq, htag_tr]

  have hs1_pair : readBuffer s1 (8 * treeWord (2 * n)) 64 =
      Rows.hardKey sp.h 0 (Rows.c238 (heap (2 * n))) (Rows.c238 (heap (2 * n + 1))) := by
    have hmem_s1 : s1.mem = (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (GradedParent.C2.T.firstTag sp.h)).mem := funext hs1_mem
    rw [read_compression_halves s1 (8 * treeWord (2 * n)) (by unfold treeWord; omega),
      show 8 * treeWord (2 * n) + 32 = 8 * treeWord (2 * n + 1) by unfold treeWord; omega]
    have hl : readBuffer s1 (8 * treeWord (2 * n)) 32 = heap (2 * n) := by
      have hm_eq : ∀ q, q = BitVec.ofNat 64 (8 * treeWord (2 * n)) ∨ q = BitVec.ofNat 64 (8 * treeWord (2 * n) + 8) ∨
          q = BitVec.ofNat 64 (8 * treeWord (2 * n) + 16) ∨ q = BitVec.ofNat 64 (8 * treeWord (2 * n) + 24) →
          s1.getMem q = s.getMem q := by
        intro q hq; rw [hs1_mem]
        exact setHalfword_dword_ne s _ _ q (by unfold treeWord; omega) (by unfold treeWord; omega) (by
          intro eq; have hv := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv
          rcases hq with rfl|rfl|rfl|rfl <;>
            (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv; unfold treeWord at hv; omega))
      rw [read_digest_words s1 _ (by unfold treeWord; omega),
        hm_eq _ (Or.inl rfl), hm_eq _ (Or.inr (Or.inl rfl)),
        hm_eq _ (Or.inr (Or.inr (Or.inl rfl))), hm_eq _ (Or.inr (Or.inr (Or.inr rfl))),
        ← read_digest_words s _ (by unfold treeWord; omega)]
      exact hm.fresh (2 * n) (by omega) (by omega) (by omega)
    have hr : readBuffer s1 (8 * treeWord (2 * n + 1)) 32 = GradedParent.C2.T.firstTag sp.h ++ (heap (2 * n + 1)).extractLsb' 0 240 := by
      rw [read_buffer_memory_congr s1 _ hmem_s1]
      have horig : nodeDigest s (2 * n + 1) = heap (2 * n + 1) := hm.fresh (2 * n + 1) (by omega) (by omega) (by omega)
      have hfit : 8 * treeWord (2 * n + 1) + 30 + 2 ≤ 2^64 := by unfold treeWord; omega
      have hlow (k : Nat) (hk : k < 3) :
          (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (GradedParent.C2.T.firstTag sp.h)).getMem
            (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 8 * k)) =
            s.getMem (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 8 * k)) :=
        setHalfword_dword_ne _ _ _ _ (by unfold treeWord; omega) hfit (by
          intro eq; have hv := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega),
            Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv; omega)
      have h3 : (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (GradedParent.C2.T.firstTag sp.h)).getMem
            (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 24)) =
            GradedParent.C2.T.firstTag sp.h ++ (s.getMem (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 24))).extractLsb' 0 48 := by
        simpa [show 8 * treeWord (2 * n + 1) + 30 - 6 = 8 * treeWord (2 * n + 1) + 24 by omega] using
          setHalfword_dword_eq s (8 * treeWord (2 * n + 1) + 30) (GradedParent.C2.T.firstTag sp.h) (by unfold treeWord; omega) hfit
      rw [read_digest_words _ _ (by unfold treeWord; omega),
        show 8 * treeWord (2 * n + 1) = 8 * treeWord (2 * n + 1) + 8 * 0 by omega,
        show 8 * treeWord (2 * n + 1) + 8 = 8 * treeWord (2 * n + 1) + 8 * 1 by omega,
        show 8 * treeWord (2 * n + 1) + 16 = 8 * treeWord (2 * n + 1) + 8 * 2 by omega,
        hlow 0 (by decide), hlow 1 (by decide), hlow 2 (by decide),
        show 8 * treeWord (2 * n + 1) + 8 * 0 = 8 * treeWord (2 * n + 1) by omega,
        show 8 * treeWord (2 * n + 1) + 8 * 1 = 8 * treeWord (2 * n + 1) + 8 by omega,
        show 8 * treeWord (2 * n + 1) + 8 * 2 = 8 * treeWord (2 * n + 1) + 16 by omega, h3, ← horig]
      unfold nodeDigest; rw [read_digest_words s _ (by unfold treeWord; omega)]
      exact top16_digest_eq (GradedParent.C2.T.firstTag sp.h) _ _ _ _
    rw [hr, hl]
    have h2n8 : 2^8 ≤ 2 * n := by
      have := props.2.2.2.2.2.2.1; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.1; omega
    exact first_eq_tagged_pair sp.h (heap (2 * n)) (heap (2 * n + 1))
      (c7Heap_canonical o msg salts (2 * n) h2n8 (by omega))
      (c7Heap_canonical o msg salts (2 * n + 1) (by omega) (by omega))
  let r0 := Rows.hardKey sp.h 0 (Rows.c238 (heap (2 * n))) (Rows.c238 (heap (2 * n + 1)))
  have hs1_pair' : readBuffer s1 (8 * treeWord (2 * n)) 64 = r0 := hs1_pair
  let y0 := o.compression (readBuffer s1 (8 * treeWord (2 * n)) 64)
  let s2 := execInstrBr (writeBits s1 0 y0) (.ADDI .x10 .x14 0)
  have hs2_pad : ScratchPad s2 sp.h := by
    have hq (q : Word) (hq : q = 32 ∨ q = 40 ∨ q = 48 ∨ q = 56) : s2.getMem q = s.getMem q := by
      simp only [s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [writeBits_memory_outside _ _ q y0 (by
        intro i hi eq; have hv := congrArg BitVec.toNat eq
        have hqnat : q.toNat ≥ 32 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
        have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
        have : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
          rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
            alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)]
      rw [hs1_mem]
      exact setHalfword_dword_ne s _ _ q (by unfold treeWord; omega) (by unfold treeWord; omega) (by
        intro eq; have hv := congrArg BitVec.toNat eq
        have hqnat : q.toNat ≤ 56 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv; unfold treeWord at hv; omega)
    exact ⟨(hq 32 (Or.inl rfl)).trans st.pad.1, (hq 40 (Or.inr (Or.inl rfl))).trans st.pad.2.1,
           (hq 48 (Or.inr (Or.inr (Or.inl rfl)))).trans st.pad.2.2.1,
           (hq 56 (Or.inr (Or.inr (Or.inr rfl)))).trans st.pad.2.2.2⟩
  have hs2_buf0 : readBuffer s2 0 32 = y0 := by
    have m : s2.mem = (writeBits s1 0 y0).mem := by simp [s2, execInstrBr, mem_setPC, mem_setReg]
    have congr' : readBuffer s2 0 32 = readBuffer (writeBits s1 0 y0) 0 32 := read_buffer_memory_congr s2 (writeBits s1 0 y0) m 0 32
    rw [congr']
    have w := write_bits_digest (bits := 256) s1 0 0 y0 (by decide) (by decide)
    rw [Nat.add_zero, Nat.mul_zero] at w
    change readBuffer (writeBits s1 (BitVec.ofNat 64 0) y0) 0 32 = y0
    exact w.trans BitVec.extractLsb'_eq_self
  let s3 := fixedContCalls o (sp.k - 2) s2
  obtain ⟨hchain, hs3_pad, hs3_mem⟩ := cont_calls_chain o sp.h (sp.k - 2) s2 hs2_pad
  let s4 := execInstrBr s3 (.ADDI .x12 .x25 (BitVec.ofNat 12 (immDst u)))
  have hs4_buf : readBuffer s4 0 64 = cont sp.h (hardChain o.compression sp.h r0 (sp.k - 2)) := by
    have m : s4.mem = s3.mem := by simp [s4, execInstrBr, mem_setPC, mem_setReg]
    rw [read_buffer_memory_congr s4 s3 m 0 64, read_compression_halves s3 0 (by decide),
      scratch_readBuffer s3 sp.h hs3_pad, hchain, hs2_buf0]
    have hiter : ∀ m (x : Key),
        Nat.iterate (fun y => o.compression (cont sp.h y)) m (o.compression x) =
          hardChain o.compression sp.h x m := by
      intro m x; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
    change (cont sp.h _ = cont sp.h _)
    congr 1; dsimp [y0]; rw [hs1_pair']; exact hiter (sp.k - 2) r0
  have hlast_eq : o.compression (readBuffer s4 0 64) = hardChain o.compression sp.h r0 (sp.k - 1) := by
    rw [hs4_buf]
    have hk : sp.k - 1 = (sp.k - 2) + 1 := by have := props.2.1; omega
    rw [hk]; rfl
  have hs4_reg : ∀ r, s3.getReg r = s2.getReg r := by
    have aux : ∀ m x r, (fixedContCalls o m x).getReg r = x.getReg r := by
      intro m x r; induction m generalizing x with
      | zero => rfl
      | succ m ih => exact (ih _).trans (writeBits_register ..)
    exact aux (sp.k - 2) s2
  have hs4_x25 : s4.getReg .x25 = wordAddress (treeWord nb) := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, hs4_reg]
    simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, writeBits_register]
    simpa [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, MachineState.setHalfword,
      TwoPermutationPrototype.Opening.getReg_setMem] using st.x25
  have hs4_x27 : s4.getReg .x27 = BitVec.ofNat 64 sp.mask := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, hs4_reg]
    simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, writeBits_register]
    simpa [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, MachineState.setHalfword,
      TwoPermutationPrototype.Opening.getReg_setMem] using st.x27
  have hfinal_mem : (fixedIter o sp u nb s).mem =
      (writeBits s4 (BitVec.ofNat 64 (8 * treeWord n)) (Rows.hardStore sp.h (hardChain o.compression sp.h r0 (sp.k - 1)))).mem := by
    show (maskParent s4 nb u sp (o.compression (readBuffer s4 0 64))).mem = _
    exact (maskParent_mem s4 nb u sp hsp (o.compression (readBuffer s4 0 64)) hu64 hle_u hnb65 hs4_x25 hs4_x27).trans
      (by rw [hlast_eq]; rfl)
  have hnode_s4 (j : Nat) (hj : j ≠ 2 * n + 1) (hjhi : j < 2^17) : nodeDigest s4 j = nodeDigest s j := by
    unfold nodeDigest
    rw [read_buffer_memory_congr s4 s3 (by simp [s4, execInstrBr, mem_setPC, mem_setReg])]
    have h3 : ∀ q : Word, (2^12 ≤ q.toNat) → s3.getMem q = s1.getMem q := by
      intro q hq
      rw [hs3_mem q (by intro h; subst h; simp at hq) (by intro h; subst h; simp at hq)
          (by intro h; subst h; simp at hq) (by intro h; subst h; simp at hq)]
      simp only [s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact writeBits_memory_outside s1 0 q y0 (by
        intro i hi eq; have hv := congrArg BitVec.toNat eq
        have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
        have : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
          rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
            alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
    have al : (8 * treeWord j) % 8 = 0 := by unfold treeWord; omega
    rw [read_digest_words s3 _ al, read_digest_words s _ al]
    have step (k : Nat) (hk : k < 4) :
        s3.getMem (BitVec.ofNat 64 (8 * treeWord j + 8 * k)) = s.getMem (BitVec.ofNat 64 (8 * treeWord j + 8 * k)) := by
      rw [h3 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)]; unfold treeWord; omega),
        hs1_mem]
      exact setHalfword_dword_ne s _ _ _ (by unfold treeWord; omega) (by unfold treeWord; omega) (by
        intro eq; have hv := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega),
          Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv
        unfold treeWord at hv; omega)
    rw [show 8 * treeWord j = 8 * treeWord j + 8 * 0 by omega,
        show 8 * treeWord j + 8 = 8 * treeWord j + 8 * 1 by omega,
        show 8 * treeWord j + 16 = 8 * treeWord j + 8 * 2 by omega,
        show 8 * treeWord j + 24 = 8 * treeWord j + 8 * 3 by omega,
        step 0 (by decide), step 1 (by decide), step 2 (by decide), step 3 (by decide)]
  have hval_n : Rows.hardStore sp.h (hardChain o.compression sp.h r0 (sp.k - 1)) = heap n := by
    dsimp only [heap]
    rw [c7Heap_hard o msg salts sp hsp n hlo hnhi]; unfold hardParent
    rw [props.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hn_lt32 : n < 32768 := by
    rw [props.2.2.2.2.2.2.1] at hnhi
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.2.1; omega
  have cap : 8 * treeWord n + 32 ≤ 2^64 := by unfold treeWord; omega
  have hs4_high (w : Nat) (hwlo : 537133572 ≤ w) (hwhi : w < 2^33) : memoryView s4 w = before w := by
    change s4.getMem (wordAddress w) = before w
    simp only [s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hw4 : (wordAddress w).toNat = 8 * w := by unfold wordAddress; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hs3_mem _ (by intro h; have := congrArg BitVec.toNat h; simp [hw4] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [hw4] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [hw4] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [hw4] at this; omega)]
    simp only [s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [writeBits_memory_outside s1 0 _ y0 (by
      intro i hi eq; have hv := congrArg BitVec.toNat eq
      have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
      have : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
        rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
          alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega), hs1_mem,
      setHalfword_dword_ne s _ _ _ (by unfold treeWord; omega) (by unfold treeWord; omega) (by
        intro eq; have hv := congrArg BitVec.toNat eq
        rw [hw4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)] at hv; unfold treeWord at hv; omega)]
    exact hm.high w hwlo hwhi
  constructor
  · intro j jlo jhi j16
    unfold nodeDigest; rw [read_buffer_memory_congr _ _ hfinal_mem]
    by_cases eq : j = n
    · subst j
      have w := write_bits_digest (bits := 256) s4 (8 * treeWord n) 0
        (Rows.hardStore sp.h (hardChain o.compression sp.h r0 (sp.k - 1))) (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at w
      exact w.trans hval_n
    · rw [write_bits_read_outside (bits := 256) s4 _ (8 * treeWord n) (8 * treeWord j) 32 cap
        (by unfold treeWord; omega)
        (by by_cases lt : j < n <;> (unfold treeWord; omega))]
      rw [show readBuffer s4 (8 * treeWord j) 32 = nodeDigest s4 j from rfl, hnode_s4 j (by omega) (by omega)]
      exact hm.fresh j (by omega) (by omega) j16
  · intro j jlo j16
    unfold nodeDigest; rw [read_buffer_memory_congr _ _ hfinal_mem]
    by_cases eq : j = n
    · subst j
      have w := write_bits_digest (bits := 256) s4 (8 * treeWord n) 0
        (Rows.hardStore sp.h (hardChain o.compression sp.h r0 (sp.k - 1))) (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at w
      rw [w, hval_n]
    · rw [write_bits_read_outside (bits := 256) s4 _ (8 * treeWord n) (8 * treeWord j) 32 cap
        (by unfold treeWord; omega)
        (by by_cases lt : j < n <;> (unfold treeWord; omega))]
      by_cases hjodd : j = 2 * n + 1
      · subst j
        have hm_eq : nodeDigest s4 (2 * n + 1) =
            nodeDigest (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (firstTag sp.h)) (2 * n + 1) := by
          unfold nodeDigest
          rw [read_buffer_memory_congr s4 s3 (by simp [s4, execInstrBr, mem_setPC, mem_setReg])]
          have al : (8 * treeWord (2 * n + 1)) % 8 = 0 := by unfold treeWord; omega
          rw [read_digest_words s3 _ al, read_digest_words _ _ al]
          have step (k : Nat) (hk : k < 4) :
              s3.getMem (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 8 * k)) =
                (s.setHalfword (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 30)) (firstTag sp.h)).getMem
                  (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 8 * k)) := by
            have hqge : 2^12 ≤ (BitVec.ofNat 64 (8 * treeWord (2 * n + 1) + 8 * k)).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega)]; unfold treeWord; omega
            rw [hs3_mem _
                (by intro h; have := congrArg BitVec.toNat h; rw [show (0 : Word).toNat = 0 from rfl] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h; rw [show (8 : Word).toNat = 8 from rfl] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h; rw [show (16 : Word).toNat = 16 from rfl] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h; rw [show (24 : Word).toNat = 24 from rfl] at this; omega)]
            simp only [s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
            rw [writeBits_memory_outside s1 0 _ y0 (by
              intro i hi eq; have hv := congrArg BitVec.toNat eq
              have hi' : i < 32 := by unfold COMPRESSION_OUTPUT_LENGTH at hi; omega
              have : (alignToDword (0 + BitVec.ofNat 64 i)).toNat = 8 * (i / 8) := by
                rw [show (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i from BitVec.zero_add _,
                  alignToDword_ofNat i (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega), hs1_mem]
          rw [show 8 * treeWord (2 * n + 1) = 8 * treeWord (2 * n + 1) + 8 * 0 by omega,
              show 8 * treeWord (2 * n + 1) + 8 = 8 * treeWord (2 * n + 1) + 8 * 1 by omega,
              show 8 * treeWord (2 * n + 1) + 16 = 8 * treeWord (2 * n + 1) + 8 * 2 by omega,
              show 8 * treeWord (2 * n + 1) + 24 = 8 * treeWord (2 * n + 1) + 8 * 3 by omega,
              step 0 (by decide), step 1 (by decide), step 2 (by decide), step 3 (by decide)]
        rw [show readBuffer s4 (8 * treeWord (2 * n + 1)) 32 = nodeDigest s4 (2 * n + 1) from rfl, hm_eq,
          c238_of_set_top16 s (2 * n + 1) (firstTag sp.h) (by omega)]
        exact hm.c238_ok (2 * n + 1) (by omega) j16
      · rw [show readBuffer s4 (8 * treeWord j) 32 = nodeDigest s4 j from rfl, hnode_s4 j hjodd (by omega)]
        exact hm.c238_ok j (by omega) j16
  · intro j jlo jhi
    have hn_lt : n < 65536 := by omega
    unfold nodeDigest; rw [read_buffer_memory_congr _ _ hfinal_mem,
      write_bits_read_outside (bits := 256) s4 _ (8 * treeWord n) (8 * treeWord j) 32 cap
        (by unfold treeWord; omega)
        (Or.inr (by unfold treeWord; omega)),
      show readBuffer s4 (8 * treeWord j) 32 = nodeDigest s4 j from rfl,
      hnode_s4 j (by omega) jhi]
    exact hm.lanes j jlo jhi
  · intro w hwlo hwhi
    rw [← read_word, read_buffer_memory_congr _ _ hfinal_mem,
      write_bits_read_outside (bits := 256) s4 _ (8 * treeWord n) (8 * w) 8 cap (by omega)
        (Or.inr (by unfold treeWord; omega)), read_word]
    exact hs4_high w hwlo hwhi

private theorem hgrp_m (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (sp : Spec) (hsp : sp ∈ specs) (m u nb rem : Nat) (x : MachineState)
    (hu : u + m ≤ sp.unroll) (hnlo : sp.cnt ≤ nb + 1 - (u + m)) (hnhi : nb < 2 * sp.cnt) (hmn : u + m ≤ nb)
    (st : HardLvl x sp nb rem) (px : x.pc = wordPC (sp.startPC + 7 + u * iterLen sp))
    (mx : HardMem (c7Heap o msg salts) before (nb - u) x) :
    HardMem (c7Heap o msg salts) before (nb - (u + m)) (fixedGroup o sp m u nb x) := by
  induction m generalizing u x with
  | zero => simpa only [fixedGroup, Nat.add_zero] using mx
  | succ m ih =>
    have props := spec_props sp hsp
    have hhit : fixedIter o sp u nb x ∈ support (iterTrace sp u nb x) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedIter o sp u nb x, sp.k)
      change (_, _) ∈ support (o.run (iterTrace sp u nb x)); rw [counted_iter o sp hsp]; simp
    have hhi65 : nb < 65536 := by
      rw [props.2.2.2.2.2.2.1] at hnhi
      have : 2 * 2^sp.d ≤ 2^15 := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨st', px'⟩ := hard_iter_post sp hsp u nb rem (by omega) (by omega) hhi65 x _ st px hhit
    have mx' := fixedIter_content o msg salts before sp hsp u nb rem (by omega) (by omega) hnhi x st mx
    have hmx'' : HardMem (c7Heap o msg salts) before (nb - (u + 1)) (fixedIter o sp u nb x) := by
      simpa only [show nb - u - 1 = nb - (u + 1) by omega] using mx'
    simpa only [fixedGroup, show u + 1 + m = u + (m + 1) by omega] using
      ih (u + 1) (fixedIter o sp u nb x) (by omega) (by omega) (by omega) st' px' hmx''

private theorem stepGrp_pc_back (sp : Spec) (hsp : sp ∈ specs) (t : MachineState) (g' n : Nat)
    (hg' : g' + 1 < 2048) (st : HardLvl t sp n (g' + 2)) (hhi : n < 65536)
    (pt : t.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp)) :
    (stepGrp sp t).pc = wordPC (sp.startPC + 7) := by
  have hlt : 4 * (sp.unroll * iterLen sp + 3) < 4096 := by
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hback : wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) +
      signExtend13 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))) = wordPC (sp.startPC + 7) := by
    unfold wordPC; apply BitVec.eq_of_toNat_eq
    have hse := signExtend13_neg (4 * (sp.unroll * iterLen sp + 3)) (by omega) hlt
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  obtain ⟨_, hx26_pre⟩ := stepGrp_sentinel sp t n st.x26
  let t3 := beforeGrp sp t
  have hx25pre : t3.getReg .x25 = wordAddress (treeWord (n - sp.unroll)) := by
    have h := stepGrp_x25 sp hsp t n (by
      have hu := spec_unroll_bounds sp hsp
      rw [st.shape]
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)) hhi st.x25
    unfold stepGrp at h
    rw [bne_getReg] at h
    exact h
  have hne : t3.getReg .x25 ≠ t3.getReg .x26 := by
    rw [hx25pre, hx26_pre]
    apply treeWord_addr_ne (by omega) (by have := spec_cnt_lt sp hsp; omega)
    exact (sub_group sp.unroll sp.cnt n g' (by
      have := spec_unroll_bounds sp hsp
      omega) st.shape).2
  have hcond : (t3.getReg .x25 != t3.getReg .x26) = true := by
    rw [bne_iff_ne]; exact hne
  have pt3 : t3.pc = wordPC (sp.startPC + 7 + sp.unroll * iterLen sp + 3) := beforeGrp_pc sp t pt
  change (execInstrBr t3 (.BNE .x25 .x26 (BitVec.ofNat 13 (8192 - 4 * (sp.unroll * iterLen sp + 3))))).pc = _
  simp only [execInstrBr, hcond, ite_true, pc_setPC, pt3]
  exact hback

private theorem fgIter_one (o : Oracle) (sp : Spec) (p : Nat × MachineState) :
    fgIter o sp 1 p = fgStep o sp p := rfl

private theorem fgIter_succ (o : Oracle) (sp : Spec) (g : Nat) (p : Nat × MachineState) :
    fgIter o sp (g + 1) p = fgIter o sp g (fgStep o sp p) := rfl

private theorem fixedGroups_one (o : Oracle) (sp : Spec) (n : Nat) (x : MachineState) :
    fixedGroups o sp 1 n x = stepGrp sp (fixedGroup o sp sp.unroll 0 n x) := by
  rw [fixedGroups, fgIter_one, fgStep]

private theorem fixedGroups_succ (o : Oracle) (sp : Spec) (g n : Nat) (x : MachineState) :
    fixedGroups o sp (g + 1) n x = fixedGroups o sp g (n - sp.unroll) (stepGrp sp (fixedGroup o sp sp.unroll 0 n x)) := by
  rw [fixedGroups, fixedGroups, fgIter_succ, fgStep]

private theorem hardMem_mem_eq (heap : Nat → BitVec 256) (before : Memory) (m : Nat) (s t : MachineState)
    (hmem : ∀ a, s.getMem a = t.getMem a)
    (ht : HardMem heap before m t) : HardMem heap before m s := by
  have hm : s.mem = t.mem := funext hmem
  have hnd (j : Nat) : nodeDigest s j = nodeDigest t j := by
    unfold nodeDigest
    exact read_buffer_memory_congr s t hm (8 * treeWord j) 32
  exact ⟨fun j a b c => (hnd j).trans (ht.fresh j a b c),
         fun j a b => by rw [hnd j]; exact ht.c238_ok j a b,
         fun j a b => (hnd j).trans (ht.lanes j a b),
         fun w a b => (hmem (wordAddress w)).trans (ht.high w a b)⟩

attribute [local irreducible] fixedGroup fgStep fgIter fixedGroups stepGrp groupTrace groupsTrace nodeDigest in
private theorem hgrps_m_aux (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (sp : Spec) (hsp : sp ∈ specs) :
    ∀ (k n : Nat) (x : MachineState),
      k + 1 ≤ sp.cnt / sp.unroll → sp.cnt ≤ n + 1 - sp.unroll * (k + 1) → n < 2 * sp.cnt →
      HardLvl x sp n (k + 1) → x.pc = wordPC (sp.startPC + 7) →
      HardMem (c7Heap o msg salts) before n x →
      HardMem (c7Heap o msg salts) before (n - sp.unroll * (k + 1)) (fixedGroups o sp (k + 1) n x) := by
  have props := spec_props sp hsp
  have hun := spec_unroll_bounds sp hsp
  intro k
  induction k with
  | zero =>
    intro n x hgmax hnlo hnhi st px mx
    have hmg := hgrp_m o msg salts before sp hsp sp.unroll 0 n 1 x (by omega)
      (by simpa only [Nat.zero_add, Nat.mul_one] using hnlo) hnhi
      (by have := props.2.2.2.2.2.2.2.1; rw [Nat.mul_one] at hnlo; omega)
      st (by simpa using px) (by simpa using mx)
    rw [fixedGroups_one, Nat.mul_one]
    exact hardMem_mem_eq _ _ _ _ _ (stepGrp_mem_eq sp _) (by simpa only [Nat.zero_add] using hmg)
  | succ k ih =>
    intro n x hgmax hnlo hnhi st px mx
    have hhi65 : n < 65536 := by
      rw [props.2.2.2.2.2.2.1] at hnhi
      have : 2 * 2^sp.d ≤ 2^15 := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 : sp.unroll * (k + 2) = sp.unroll + sp.unroll * (k + 1) := by ring
    have hun_le_n : sp.unroll ≤ n := by
      have := props.2.2.2.2.2.2.2.1; rw [h2] at hnlo; omega
    have hmg := hgrp_m o msg salts before sp hsp sp.unroll 0 n (k + 2) x (by omega)
      (by rw [h2] at hnlo; omega) hnhi (by omega) st (by simpa using px) (by simpa using mx)
    have mt2 := hardMem_mem_eq _ _ _ _ _ (stepGrp_mem_eq sp _) (by simpa only [Nat.zero_add] using hmg)
    have hhit : fixedGroup o sp sp.unroll 0 n x ∈ support (groupTrace sp sp.unroll 0 n x) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedGroup o sp sp.unroll 0 n x, (sp.unroll * sp.k : Nat))
      change (_, _) ∈ support (o.run (groupTrace sp sp.unroll 0 n x)); rw [counted_group o sp hsp sp.unroll 0 n x]; simp
    obtain ⟨st', pt'⟩ := group_post sp hsp sp.unroll 0 n (k + 2) (by omega) (by omega) hhi65 x _ st (by simpa using px) hhit
    have hcnt : sp.cnt / sp.unroll ≤ 512 := by
      simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hg2 : k + 1 < 2048 := by omega
    have hreg_sg := stepGrp_reg_other sp (fixedGroup o sp sp.unroll 0 n x)
    have hmem_sg := stepGrp_mem_eq sp (fixedGroup o sp sp.unroll 0 n x)
    have hn96 : 96 ≤ n := by
      have hc := spec_cnt_256 sp hsp
      have sh := st.shape
      omega
    obtain ⟨hx26_sg, _⟩ := stepGrp_sentinel sp (fixedGroup o sp sp.unroll 0 n x) n st'.x26
    have pt2 := stepGrp_pc_back sp hsp (fixedGroup o sp sp.unroll 0 n x) k n hg2 st' hhi65 (by simpa using pt')
    have st2 : HardLvl (stepGrp sp (fixedGroup o sp sp.unroll 0 n x)) sp (n - sp.unroll) (k + 1) :=
      ⟨⟨⟨(hreg_sg .x5 (by decide) (by decide) (by decide) (by decide)).trans st'.h0,
         (hreg_sg .x11 (by decide) (by decide) (by decide) (by decide)).trans st'.width,
         (hreg_sg .x13 (by decide) (by decide) (by decide) (by decide)).trans st'.kind,
         (hreg_sg .x9 (by decide) (by decide) (by decide) (by decide)).trans st'.heap,
         (hreg_sg .x8 (by decide) (by decide) (by decide) (by decide)).trans st'.out,
         (hreg_sg .x1 (by decide) (by decide) (by decide) (by decide)).trans st'.mask⟩,
        (hreg_sg .x14 (by decide) (by decide) (by decide) (by decide)).trans st'.x14⟩,
       stepGrp_x24 sp hsp _ n hun_le_n hn96 hhi65 st'.x24 st'.x28,
       stepGrp_x25 sp hsp _ n hun_le_n hhi65 st'.x25,
       stepGrp_x28 sp hsp _ n hun_le_n hn96 hhi65 st'.x24 st'.x28,
       (hreg_sg .x16 (by decide) (by decide) (by decide) (by decide)).trans st'.x16,
       (hreg_sg .x17 (by decide) (by decide) (by decide) (by decide)).trans st'.x17,
       (hreg_sg .x27 (by decide) (by decide) (by decide) (by decide)).trans st'.x27,
       hx26_sg,
       by exact (sub_group sp.unroll sp.cnt n k (by omega) st'.shape).1,
       ⟨(hmem_sg 32).trans st'.pad.1, (hmem_sg 40).trans st'.pad.2.1,
        (hmem_sg 48).trans st'.pad.2.2.1, (hmem_sg 56).trans st'.pad.2.2.2⟩⟩
    rw [fixedGroups_succ, show n - sp.unroll * (k + 2) = n - sp.unroll - sp.unroll * (k + 1) by rw [h2]; omega]
    exact ih (n - sp.unroll) (stepGrp sp (fixedGroup o sp sp.unroll 0 n x)) (by omega) (by rw [h2] at hnlo; omega) (by omega) st2 pt2 mt2

private theorem hgrps_m (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (sp : Spec) (hsp : sp ∈ specs) (g n : Nat) (x : MachineState)
    (hg : 1 ≤ g) (hgmax : g ≤ sp.cnt / sp.unroll) (hnlo : sp.cnt ≤ n + 1 - sp.unroll * g) (hnhi : n < 2 * sp.cnt)
    (st : HardLvl x sp n g) (px : x.pc = wordPC (sp.startPC + 7))
    (mx : HardMem (c7Heap o msg salts) before n x) :
    HardMem (c7Heap o msg salts) before (n - sp.unroll * g) (fixedGroups o sp g n x) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  exact hgrps_m_aux o msg salts before sp hsp k n x hgmax hnlo hnhi st px mx

private theorem hlvl_aux (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (ls : List Spec) (hls : ∀ sp ∈ ls, sp ∈ specs)
    (adj : ∀ i (hi : i + 1 < ls.length),
      (ls[i]'(by omega)).startPC + 7 + (ls[i]'(by omega)).unroll * iterLen (ls[i]'(by omega)) + 4 = (ls[i+1]'hi).startPC ∧
      (ls[i]'(by omega)).cnt - 1 = 2 * (ls[i+1]'hi).cnt - 1)
    (x : MachineState) (rb : HardBase x)
    (hz : x.getMem 32 = 0 ∧ x.getMem 40 = 0 ∧ x.getMem 48 = 0 ∧ ∃ t0 : BitVec 16, x.getMem 56 = t0 ++ (0 : BitVec 48))
    (hcur : match ls with
       | [] => True
       | sp :: _ => x.getReg .x24 = wordAddress (treeWord (2 * (2 * sp.cnt - 1))) ∧
                    x.getReg .x25 = wordAddress (treeWord (2 * sp.cnt - 1)) ∧
                    x.pc = wordPC sp.startPC ∧
                    HardMem (c7Heap o msg salts) before (2 * sp.cnt - 1) x) :
    match ls.getLast? with
    | none => True
    | some sp => HardMem (c7Heap o msg salts) before (sp.cnt - 1) (fixedLevels o ls x) := by
  induction ls generalizing x with
  | nil => trivial
  | cons sp rest ih =>
    obtain ⟨hx24, hx25, hpx, hmx⟩ := hcur
    have hsp := hls sp (by simp)
    have props := spec_props sp hsp
    have hun := spec_unroll_bounds sp hsp
    have hs_out := hard_setup_run sp hsp x (2 * sp.cnt - 1) rfl rb hx24 hx25 hz hpx
    have hms : HardMem (c7Heap o msg salts) before (2 * sp.cnt - 1) (afterSetup sp x) := by
      have hnd (j : Nat) (hj : j < 2^17) : nodeDigest (afterSetup sp x) j = nodeDigest x j := by
        unfold nodeDigest; have al : (8 * treeWord j) % 8 = 0 := by unfold treeWord; omega
        rw [read_digest_words _ _ al, read_digest_words _ _ al]
        have f (k : Nat) (hk : k < 4) := hs_out.2.2.2 (BitVec.ofNat 64 (8 * treeWord j + 8 * k)) (by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega), show (56 : Word).toNat = 56 from rfl] at this
          unfold treeWord at this; omega)
        rw [show 8 * treeWord j = 8 * treeWord j + 8 * 0 by omega,
        show 8 * treeWord j + 8 = 8 * treeWord j + 8 * 1 by omega,
        show 8 * treeWord j + 16 = 8 * treeWord j + 8 * 2 by omega,
        show 8 * treeWord j + 24 = 8 * treeWord j + 8 * 3 by omega,
        f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide)]
      exact ⟨fun j a b c => (hnd j (by omega)).trans (hmx.fresh j a b c),
             fun j a b => by rw [hnd j (by omega)]; exact hmx.c238_ok j a b,
             fun j a b => (hnd j b).trans (hmx.lanes j a b),
             fun w a b => (hs_out.2.2.2 _ (by
               intro h; have := congrArg BitVec.toNat h
               simp [wordAddress, BitVec.toNat_ofNat] at this; omega)).trans (hmx.high w a b)⟩
    have hdiv_pos : 1 ≤ sp.cnt / sp.unroll := Nat.div_pos props.2.2.2.2.2.2.2.1 (by omega)
    have hmul_cnt : sp.unroll * (sp.cnt / sp.unroll) = sp.cnt :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero props.2.2.2.2.2.2.2.2.1)
    have hml := hgrps_m o msg salts before sp hsp (sp.cnt / sp.unroll) (2 * sp.cnt - 1) (afterSetup sp x)
      hdiv_pos (le_refl _) (by omega) (by omega) hs_out.2.1 hs_out.2.2.1 hms
    have hsub : 2 * sp.cnt - 1 - sp.unroll * (sp.cnt / sp.unroll) = sp.cnt - 1 := by omega
    rw [hsub] at hml
    cases rest with
    | nil => exact hml
    | cons sp2 rest2 =>
      have ⟨hepc, hecnt⟩ := adj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hepc hecnt
      have hhit : fixedLevel o sp x ∈ support (levelTrace sp x) := by
        apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedLevel o sp x, levelCalls sp)
        change (_, _) ∈ support (o.run (levelTrace sp x)); rw [counted_level o sp hsp]; simp
      have hpos := groups_post sp hsp (sp.cnt / sp.unroll) (2 * sp.cnt - 1)
        hdiv_pos (le_refl _) (by omega)
        (by rw [props.2.2.2.2.2.2.1]; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) props.2.2.2.2.2.2.2.2.2.2.1; omega)
        (afterSetup sp x) (fixedLevel o sp x) hs_out.2.1 hs_out.2.2.1 hhit
      exact ih (fun q hq => hls q (by simp [hq]))
        (fun i hi => adj (i + 1) (by simp at hi ⊢; omega))
        (fixedLevel o sp x) hpos.1
        ⟨hpos.2.2.2.1.1, hpos.2.2.2.1.2.1, hpos.2.2.2.1.2.2.1, contTag sp.h, hpos.2.2.2.1.2.2.2⟩
        ⟨by rw [hpos.2.1, hsub, hecnt], by rw [hpos.2.2.1, hsub, hecnt], by rw [hpos.2.2.2.2, hepc],
         by rw [← hecnt]; exact hml⟩

private theorem fixedHardAll_def (o : Oracle) (s : MachineState) :
    fixedHardAll o s = afterEpi (fixedLevels o specs (afterInit s)) := rfl

private theorem afterEpi_mem (t : MachineState) : (afterEpi t).mem = t.mem := by
  unfold afterEpi epiInstrs
  simp only [List.foldl_cons, List.foldl_nil, execInstrBr, mem_setPC, mem_setReg]

private theorem hardMem_eq_mem (heap : Nat → BitVec 256) (before : Memory) (m : Nat) (s t : MachineState)
    (hm : s.mem = t.mem) (ht : HardMem heap before m t) : HardMem heap before m s :=
  hardMem_mem_eq heap before m s t (fun a => by simp only [MachineState.getMem, hm]) ht

attribute [local irreducible] fixedHardAll fixedLevels fixedLevel fixedGroups fixedGroup afterEpi afterInit afterSetup stepGrp nodeDigest in
theorem hard_all_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (s : MachineState) (rb : BaseRegs s) (cur : Cursor s 32767)
    (pc : s.pc = wordPC 218238)
    (hm : HardMem (c7Heap o msg salts) before 32767 s) :
    HardMem (c7Heap o msg salts) before 255 (fixedHardAll o s) := by
  have hst := afterInit_state s rb cur pc
  have hinit_m : HardMem (c7Heap o msg salts) before 32767 (afterInit s) := by
    have hnd (j : Nat) (hj : j < 2^17) : nodeDigest (afterInit s) j = nodeDigest s j := by
      unfold nodeDigest; have al : (8 * treeWord j) % 8 = 0 := by unfold treeWord; omega
      rw [read_digest_words _ _ al, read_digest_words _ _ al]
      have f (k : Nat) (hk : k < 4) : (afterInit s).getMem (BitVec.ofNat 64 (8 * treeWord j + 8 * k)) =
          s.getMem (BitVec.ofNat 64 (8 * treeWord j + 8 * k)) :=
        hst.2.2.2.2.2.2.2.1 _
          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega), show (32 : Word).toNat = 32 from rfl] at this; unfold treeWord at this; omega)
          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega), show (40 : Word).toNat = 40 from rfl] at this; unfold treeWord at this; omega)
          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega), show (48 : Word).toNat = 48 from rfl] at this; unfold treeWord at this; omega)
          (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold treeWord; omega), show (56 : Word).toNat = 56 from rfl] at this; unfold treeWord at this; omega)
      rw [show 8 * treeWord j = 8 * treeWord j + 8 * 0 by omega,
          show 8 * treeWord j + 8 = 8 * treeWord j + 8 * 1 by omega,
          show 8 * treeWord j + 16 = 8 * treeWord j + 8 * 2 by omega,
          show 8 * treeWord j + 24 = 8 * treeWord j + 8 * 3 by omega,
          f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide)]
    exact ⟨fun j a b c => (hnd j (by omega)).trans (hm.fresh j a b c),
           fun j a b => by rw [hnd j (by omega)]; exact hm.c238_ok j a b,
           fun j a b => (hnd j b).trans (hm.lanes j a b),
           fun w a b => (hst.2.2.2.2.2.2.2.1 _
             (by intro h; have := congrArg BitVec.toNat h; simp [wordAddress, BitVec.toNat_ofNat] at this; omega)
             (by intro h; have := congrArg BitVec.toNat h; simp [wordAddress, BitVec.toNat_ofNat] at this; omega)
             (by intro h; have := congrArg BitVec.toNat h; simp [wordAddress, BitVec.toNat_ofNat] at this; omega)
             (by intro h; have := congrArg BitVec.toNat h; simp [wordAddress, BitVec.toNat_ofNat] at this; omega)).trans (hm.high w a b)⟩
  have hres := hlvl_aux o msg salts before specs (fun _ h => h) specs_adj (afterInit s) hst.1
    ⟨hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, 0, by simpa using hst.2.2.2.2.2.2.1⟩
    ⟨by simpa [specs] using hst.2.1, by simpa [specs] using hst.2.2.1, hst.2.2.2.2.2.2.2.2, hinit_m⟩
  have hlast : specs.getLast? = some ⟨8, 256, 24, 229, ⟨0, by decide⟩, 16, 222855, 0x001f⟩ := by decide
  rw [hlast] at hres
  exact hardMem_eq_mem _ _ _ _ _ (by rw [fixedHardAll_def, afterEpi_mem]) hres

#print axioms exact_steps
#print axioms hard_all_run
#print axioms hard_all_post
#print axioms hard_all_content

end CommitGolfCandidate.W64C7.UpperHard
