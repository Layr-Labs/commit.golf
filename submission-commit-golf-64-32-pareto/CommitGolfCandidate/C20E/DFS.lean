import CommitGolfCandidate.C20E.Scan
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048

open C19B.Op (Marks high lvl lvl_lt scanStep dfs picked left_len right_len)
set_option maxHeartbeats 4000000

theorem traverse (o : Oracle) {s : MachineState} {g ns : List Nat} {k len p n : Nat} (d : Nat)
    (pc : At p s) (code : covers p (dfs n d) = true) (h : ScanState k len g ns s)
    (lim : k ≤ 16777216) (space : 8*ns.length+(dfs n d).length ≤ 8000)
    (hd : d < 9) (b : lvl d n) :
    ∃ t, Reach o s t [] ∧ At (p+(dfs n d).length) t ∧
      ScanState k len g (ns++picked g n d) t ∧ high s t ∧ 8*(picked g n d).length ≤ (dfs n d).length := by
  have lenSlot (m : Nat) : 8 ≤ (scanStep m).length := by
    unfold C19B.Op.scanStep;split <;> simp [C19B.Op.scanHead]
  induction d generalizing s ns p n with
  | zero =>
    rw [dfs] at code space ⊢
    rw [C20B.picked_leaf]
    obtain ⟨r,a,v,m⟩ := scan_slot o pc code h lim (by omega) hd b
    refine ⟨_,r,a,v,m,?_⟩
    rw [(C20B.selected_length g n 0).1]
    have := lenSlot n
    unfold C19B.Op.addSlot;split <;> omega
  | succ d ih =>
    have l := lenSlot n
    have sel : (C20B.selectedNodes g n (d+1)).length ≤ 1 := by
      unfold C20B.selectedNodes;split <;> simp
    rw [dfs] at code
    simp only [covers_append] at code
    rw [dfs,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := C19B.Op.child_bounds hd b
    obtain ⟨r,a,v,m⟩ := scan_slot o pc code.1 h lim (by omega) hd b
    obtain ⟨t,rt,at',vt,mt,c⟩ := ih a code.2.1 v (by rw [List.length_append];omega) (by omega) lb
    obtain ⟨u,ru,au,vu,mu,c'⟩ := ih at' code.2.2 vt (by simp only [List.length_append];omega) (by omega) rb
    rw [C20B.picked_branch]
    refine ⟨u,(r.trans rt).trans ru,?_,?_,C20B.high_trans (C20B.high_trans m mt) mu,?_⟩
    · simpa only [Nat.add_assoc] using au
    · simpa only [List.append_assoc] using vu
    · simp only [List.length_append];omega

set_option maxHeartbeats 24000000 in
theorem scan_left : covers 5339 (dfs 2 8) = true := by decide +kernel
set_option maxHeartbeats 24000000 in
theorem scan_right : covers 9811 (dfs 3 8) = true := by decide +kernel

private theorem jal_eq_setPC (s : MachineState) (k : BitVec 21) :
    execInstrBr s (.JAL .x0 k) = s.setPC (s.pc + signExtend21 k) := rfl

private theorem setPC_mem (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

private theorem setPC_shadow_mem (s : MachineState) (w : Word) :
    (shadow (s.setPC w)).mem = (shadow s).mem := rfl

private theorem ScanState_setPC {k len : Nat} {g ns : List Nat} {t : MachineState} {w : Word}
    (vt : ScanState k len g ns t) : ScanState k len g ns (t.setPC w) := by
  have hreg : ∀ r, (t.setPC w).getReg r = t.getReg r := fun r => MachineState.getReg_setPC ..
  have hmem : (t.setPC w).mem = t.mem := setPC_mem t w
  have hsh : (shadow (t.setPC w)).mem = (shadow t).mem := setPC_shadow_mem t w
  have hshr : ∀ r, (shadow (t.setPC w)).getReg r = (shadow t).getReg r :=
    fun r => by simp [shadow, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  refine ⟨⟨⟨⟨by rw [hshr];exact vt.core.regs.trap,
    by rw [hshr];exact vt.core.regs.out,
    by rw [hshr];exact vt.core.regs.size,
    by rw [hshr];exact vt.core.regs.start,
    fun j hj => by
      have := vt.core.regs.loaded j hj
      simpa only [C19B.Op.Loaded, MachineState.getMem, hsh] using this⟩,
    fun d n hd ok b' => by
      have := vt.core.regs.flags d n hd ok b'
      simpa only [C19B.Op.flag, C19B.mb, MachineState.getByte, MachineState.getMem, hsh] using this,
    by rw [hshr];exact vt.core.regs.begin,
    by rw [hshr];exact vt.core.regs.endPtr,
    by rw [hshr];exact vt.core.regs.count,
    by rw [hshr];exact vt.core.regs.lower⟩,
    vt.core.values.congr hsh⟩,
    by rw [hreg];exact vt.root, by rw [hreg];exact vt.base,
    by rw [hreg];exact vt.values, by rw [hreg];exact vt.size,
    fun n hn => by
      have := vt.empty n hn
      simpa only [MachineState.getByte, MachineState.getMem, hmem] using this,
    fun d n hd b' => by
      have := vt.marks d n hd b'
      simpa only [C19B.Op.flag, C19B.mb, MachineState.getByte, MachineState.getMem, hsh] using this⟩

theorem scan_frontier (o : Oracle) {s : MachineState} {k len : Nat} {g : List Nat}
    (pc : At 5339 s) (lim : k ≤ 16777216) (h : ScanState k len g [] s)
    (root : capIsMarked g 1 9 = true) :
    ∃ t, Reach o s t [] ∧ At 4376 t ∧ ScanState k len g (capFrontierNodes g 1 9) t ∧ high s t := by
  have c := (C19B.Op.caps g).count
  have l := traverse o 8 pc scan_left h lim (by rw [left_len];decide)
    (by decide) (by unfold lvl;decide)
  rw [left_len] at l
  obtain ⟨u,ru,au,vu,mu,b⟩ := l
  rw [List.nil_append] at vu
  have r := traverse o 8 (show At 9811 u from au) scan_right vu lim (by rw [right_len];omega)
    (by decide) (by unfold lvl;decide)
  rw [right_len] at r
  obtain ⟨t,rt,at',vt,mt,_⟩ := r
  let z := execInstrBr t (.JAL .x0 2057524)
  have rz : Reach o t z [] :=
    one_step (o := o) (show At 14283 t from at')
      (show instr 14283 = some (.JAL .x0 2057524) by decide +kernel)
      (fun h => by cases h)
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have az : At 4376 z := by
    have tpc : At 14283 t := at'
    unfold At C19B.At at tpc ⊢
    change (t.pc + signExtend21 2057524).toNat = 4096 + 4 * 4376
    have hse : signExtend21 2057524 = bv (18446744073709551616 - 4 * (14283 - 4376)) := by decide
    rw [hse, BitVec.toNat_add, tpc, bv_toNat (by omega), two64]
  have e : capFrontierNodes g 1 9 = picked g 2 8 ++ picked g 3 8 := by
    rw [show (9:Nat) = 8+1 by rfl,capFrontierNodes,ite_eq_left root,picked,picked,
      ite_eq_left root,ite_eq_left root]
  rw [e]
  have jal_eq : z = t.setPC (t.pc + signExtend21 2057524) := jal_eq_setPC t 2057524
  have vz : ScanState k len g (picked g 2 8 ++ picked g 3 8) z := by
    rw [jal_eq]; exact ScanState_setPC vt
  exact ⟨z,(ru.trans rt).trans rz,az,vz,C20B.high_trans (C20B.high_trans mu mt) (fun a _ => by rw [jal_eq]; exact congrFun (setPC_mem t _) a)⟩

end C20E
