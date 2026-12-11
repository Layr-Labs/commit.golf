import CommitGolfCandidate.F64BLeafPass
import CommitGolfCandidate.F64First
import CommitGolfCandidate.F64LeafOracle
import CommitGolfCandidate.F64Entry
import CommitGolfCandidate.C3PCommitMeaning4

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev commitImg : Image := F64BImage.submission.image .commit

private theorem codeAt (n : Nat) (small : n < 262071) (u : MachineState) (op : Instr)
    (p : u.pc = cpc n) (word : Manifest.decodeBase (BSites.actual n) = some op) :
    fetch commitImg u = some (.base op) := by
  rw [BSites.fetched small p]
  unfold Manifest.decodeBase at word
  cases e : decodeInstruction (BSites.actual n) with
  | none => simp [e] at word
  | some i => cases i <;> simp_all

private theorem cpc_add (a b : Nat) : cpc a + BitVec.ofNat 64 (4 * b) = cpc (a + b) := by
  unfold cpc; rw [← BitVec.ofNat_add]; congr 1; omega

private theorem shift_shift (d1 d2 : Word) (s : MachineState) :
    Relocate.shift d1 (Relocate.shift d2 s) = Relocate.shift (d2 + d1) s := by
  unfold Relocate.shift; simp [MachineState.setPC, BitVec.add_assoc]

theorem shift_setPC (d p : Word) (s : MachineState) :
    Relocate.shift d (s.setPC p) = s.setPC (p + d) := rfl

private theorem shift_sub_cancel (p : Word) (s : MachineState) :
    Relocate.shift (p - s.pc) s = s.setPC p := by
  change s.setPC (s.pc + (p - s.pc)) = s.setPC p
  rw [BitVec.add_comm s.pc, BitVec.sub_add_cancel]

private theorem setPC_self (s : MachineState) : s.setPC s.pc = s := by cases s; rfl

/-! ### Glue instruction lists & fetch certificates -/

def prologueOpsB : List Instr :=
  [.ADDI .x18 .x10 0, .ADDI .x5 .x0 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def p12OpsB : List Instr := [.ADDI .x5 .x0 2, .ADDI .x11 .x0 32]

def p23OpsB : List Instr := [.ADDI .x5 .x0 0, .ADDI .x11 .x0 200, .ADDI .x13 .x0 1]

private theorem fetchPrologue : ∀ j : Fin 4,
    Manifest.decodeBase (BSites.actual (10291 + j.val)) = some (prologueOpsB[j.val]?.getD .EBREAK) := by
  decide +kernel

private theorem fetchP1First : ∀ j : Fin 16,
    Manifest.decodeBase (BSites.actual (10295 + j.val)) =
      some (if j.val = 0 then .ADDI .x10 .x10 192 else (pat1 j.val).instr) := by
  decide +kernel

private theorem fetchP12 : ∀ j : Fin 2,
    Manifest.decodeBase (BSites.actual (75831 + j.val)) = some (p12OpsB[j.val]?.getD .EBREAK) := by
  decide +kernel

private theorem fetchP2First : ∀ j : Fin 2,
    Manifest.decodeBase (BSites.actual (75833 + j.val)) =
      some (if j.val = 0 then .ADDI .x10 .x18 240 else (pat2 j.val).instr) := by
  decide +kernel

private theorem fetchP23 : ∀ j : Fin 3,
    Manifest.decodeBase (BSites.actual (84025 + j.val)) = some (p23OpsB[j.val]?.getD .EBREAK) := by
  decide +kernel

private theorem fetchP3First : ∀ j : Fin 8,
    Manifest.decodeBase (BSites.actual (84028 + j.val)) =
      some (if j.val = 0 then .ADDI .x10 .x18 56
            else if j.val = 2 then .ADDI .x12 .x20 200
            else (pat3 j.val).instr) := by
  decide +kernel

theorem runPrologue (s : MachineState) (hpc : s.pc = cpc 10291) (fuel : Nat) :
    execute commitImg (4 + fuel) s true =
      (do let e ← execute commitImg fuel (Entry.runOpsC s prologueOpsB) true; return e.charge 4 0) := by
  apply Entry.alu_run_c commitImg s 10291 prologueOpsB fuel hpc
  · intro j hj u hu
    have h := fetchPrologue ⟨j, hj⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact codeAt _ (by change j < 4 at hj; omega) u _ hu h
  · intro j hj t; change j + 1 < 4 at hj
    have hidx : j < 3 := by omega
    interval_cases j <;> rfl
  · intro j hj t; change j < 4 at hj; interval_cases j <;> rfl
  · intro j hj; change j < 4 at hj; interval_cases j <;> rfl

theorem runP12 (s : MachineState) (hpc : s.pc = cpc 75831) (fuel : Nat) :
    execute commitImg (2 + fuel) s true =
      (do let e ← execute commitImg fuel (Entry.runOpsC s p12OpsB) true; return e.charge 2 0) := by
  apply Entry.alu_run_c commitImg s 75831 p12OpsB fuel hpc
  · intro j hj u hu
    have h := fetchP12 ⟨j, hj⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact codeAt _ (by change j < 2 at hj; omega) u _ hu h
  · intro j hj t; change j + 1 < 2 at hj
    have hidx : j < 1 := by omega
    interval_cases j <;> rfl
  · intro j hj t; change j < 2 at hj; interval_cases j <;> rfl
  · intro j hj; change j < 2 at hj; interval_cases j <;> rfl

theorem runP23 (s : MachineState) (hpc : s.pc = cpc 84025) (fuel : Nat) :
    execute commitImg (3 + fuel) s true =
      (do let e ← execute commitImg fuel (Entry.runOpsC s p23OpsB) true; return e.charge 3 0) := by
  apply Entry.alu_run_c commitImg s 84025 p23OpsB fuel hpc
  · intro j hj u hu
    have h := fetchP23 ⟨j, hj⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact codeAt _ (by change j < 3 at hj; omega) u _ hu h
  · intro j hj t; change j + 1 < 3 at hj
    have hidx : j < 2 := by omega
    interval_cases j <;> rfl
  · intro j hj t; change j < 3 at hj; interval_cases j <;> rfl
  · intro j hj; change j < 3 at hj; interval_cases j <;> rfl

/-! ### First pairs (g = 0) for Passes 1, 2, 3 -/

private theorem exec1Step (im : Image) (s t : MachineState) (op : Instr) (fuel : Nat)
    (hf : fetch im s = some (.base op)) (hs : ordinaryStep s (.base op) = some t)
    (hc : instructionCycles (.base op) = 1) :
    execute im (1 + fuel) s true = (do let e ← execute im fuel t true; pure (e.charge 1 0)) := by
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ hf hs, hc]

private theorem listed_tail {im b a xs} (h : Listed im b (a :: xs)) : Listed im (b + 4) xs := by
  intro j hj s hp
  apply h (j + 1) (by simpa using hj)
  rw [hp, show 4 * (j + 1) = 4 + 4 * j by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl

theorem pass1First (E fuel : Nat) (s : MachineState)
    (hpc : s.pc = cpc 10295) (hx10 : s.getReg .x10 = wordAddress E)
    (hlo : 32 ≤ E) (hhi : E + 65536 ≤ 2 ^ 33)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0) :
    let sOld := (s.setReg .x10 (wordAddress (E - 32))).setPC (cpc (p1Index 0))
    let d := cpc 10295 - cpc (p1Index 0)
    execute commitImg (16 + fuel) s true =
      (do let u ← pass1Loop E 1 0 sOld
          let e ← execute commitImg fuel (Relocate.shift d u) true
          pure (e.charge 58 6)) := by
  intro sOld d
  have ready : Loop1 sOld E 0 := ⟨rfl, rfl, hlo, hhi, hx5, hx11, hx13⟩
  let xs : List Plain := List.ofFn fun j : Fin 15 => pat1 (j.val + 1)
  have hxsLen : xs.length = 15 := List.length_ofFn
  let uOld := execInstrBr sOld (.ADDI .x10 .x10 448)
  have hOldPC : uOld.pc = cpc (p1Index 0) + 4 := rfl
  have hAddEq : wordAddress (E - 32) + signExtend12 448 = s.getReg .x10 + signExtend12 192 := by
    rw [hx10, show signExtend12 (448 : BitVec 12) = BitVec.ofNat 64 (8 * 56) by decide,
        show signExtend12 (192 : BitVec 12) = BitVec.ofNat 64 (8 * 24) by decide,
        address_up, address_up]
    congr 1; omega
  have hShiftEq : Relocate.shift d uOld = execInstrBr s (.ADDI .x10 .x10 192) := by
    have h := Relocate.adjustedAdd s (cpc (p1Index 0)) .x10 (wordAddress (E - 32)) 448 192 hAddEq
    simpa only [sOld, uOld, d, hpc] using h
  have hOldHead : ∀ f, execute packedWideCommitImage (1 + f) sOld true =
      (do let e ← execute packedWideCommitImage f uOld true; pure (e.charge 1 0)) := fun f =>
    exec1Step packedWideCommitImage sOld uOld (.ADDI .x10 .x10 448) f
      (fetch_p1 0 (by decide) 0 (by decide) sOld rfl) rfl rfl
  have hNewHead : ∀ f, execute commitImg (1 + f) s true =
      (do let e ← execute commitImg f (Relocate.shift d uOld) true; pure (e.charge 1 0)) := fun f => by
    rw [hShiftEq]
    exact exec1Step commitImg s _ (.ADDI .x10 .x10 192) f
      (codeAt 10295 (by decide) s _ hpc (fetchP1First ⟨0, by decide⟩)) rfl rfl
  have hListOld : Listed packedWideCommitImage uOld.pc xs := by
    intro j hj t ht
    have hfj : j < 15 := by simpa [xs] using hj
    have hst := listedOld1 0 1 (by decide) (j + 1) (by simp [stream1]; omega) t (by
      rw [ht, hOldPC, show 4 * (j + 1) = 4 + 4 * j by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl)
    simpa [stream1, xs, Nat.mod_eq_of_lt (show j + 1 < 16 by omega)] using hst
  have hListNew : Listed commitImg (uOld.pc + d) xs := by
    intro j hj t ht
    have hfj : j < 15 := by simpa [xs] using hj
    have hpcT : t.pc = cpc (10295 + (j + 1)) := by
      rw [ht, hOldPC, show cpc (p1Index 0) + 4 + d = cpc 10295 + 4 by dsimp [d]; decide,
          cpc_next, cpc_add]; congr 1; omega
    have hdec := fetchP1First ⟨j + 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at hdec
    simpa only [xs, List.getElem_ofFn] using codeAt _ (by omega) t _ hpcT hdec
  have hEq := Relocate.spliceHead packedWideCommitImage commitImg d sOld uOld s 1 1 xs hOldHead hNewHead hListOld hListNew
  rw [hxsLen] at hEq
  apply Relocate.continueMoved packedWideCommitImage commitImg d sOld s 16 58 6 fuel _ hEq
  rw [show (16 : Nat) = 16 * 1 + 0 by rfl, pass1_run E 1 0 sOld (by decide) ready 0, map_eq_bind_pure_comp]
  apply bind_congr; intro u
  simp only [execute, pure_bind, Function.comp_apply, Relocate.cutoff, Execution.charge, Nat.add_zero]

theorem pass2First (E fuel : Nat) (s : MachineState)
    (hpc : s.pc = cpc 75833) (hx18 : s.getReg .x18 = wordAddress E)
    (hlo : 34 ≤ E) (hhi : E + 65536 ≤ 2 ^ 33)
    (hx5 : s.getReg .x5 = 2) (hx11 : s.getReg .x11 = 32) :
    let sOld := (s.setReg .x10 (wordAddress (E - 34))).setPC (cpc (p2Index 0))
    let d := cpc 75833 - cpc (p2Index 0)
    execute commitImg (2 + fuel) s true =
      (do let u ← pass2Loop E 1 0 sOld
          let e ← execute commitImg fuel (Relocate.shift d u) true
          pure (e.charge 6 0)) := by
  intro sOld d
  have ready : Loop2 sOld E 0 := ⟨rfl, rfl, hlo, hhi, hx5, hx11⟩
  let xs : List Plain := [.call]
  let uOld := execInstrBr sOld (.ADDI .x10 .x10 512)
  have hOldPC : uOld.pc = cpc (p2Index 0) + 4 := rfl
  have hAddEq : wordAddress (E - 34) + signExtend12 512 = s.getReg .x18 + signExtend12 240 := by
    rw [hx18, show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 (8 * 64) by decide,
        show signExtend12 (240 : BitVec 12) = BitVec.ofNat 64 (8 * 30) by decide,
        address_up, address_up]
    congr 1; omega
  have hShiftEq : Relocate.shift d uOld = execInstrBr s (.ADDI .x10 .x18 240) := by
    have h := Relocate.adjustedAdd s (cpc (p2Index 0)) .x18 (wordAddress (E - 34)) 512 240 hAddEq
    simpa only [sOld, uOld, d, hpc] using h
  have hOldHead : ∀ f, execute packedWideCommitImage (1 + f) sOld true =
      (do let e ← execute packedWideCommitImage f uOld true; pure (e.charge 1 0)) := fun f =>
    exec1Step packedWideCommitImage sOld uOld (.ADDI .x10 .x10 512) f
      (fetch_p2 0 (by decide) 0 (by decide) sOld rfl) rfl rfl
  have hNewHead : ∀ f, execute commitImg (1 + f) s true =
      (do let e ← execute commitImg f (Relocate.shift d uOld) true; pure (e.charge 1 0)) := fun f => by
    rw [hShiftEq]
    exact exec1Step commitImg s _ (.ADDI .x10 .x18 240) f
      (codeAt 75833 (by decide) s _ hpc (fetchP2First ⟨0, by decide⟩)) rfl rfl
  have hListOld : Listed packedWideCommitImage uOld.pc xs := by
    intro j hj t ht
    have hj0 : j = 0 := by simp [xs] at hj; omega
    subst hj0
    exact fetch_p2 0 (by decide) 1 (by decide) t (by rw [ht, hOldPC]; decide)
  have hListNew : Listed commitImg (uOld.pc + d) xs := by
    intro j hj t ht
    have hj0 : j = 0 := by simp [xs] at hj; omega
    subst hj0
    have hpcT : t.pc = cpc 75834 := by
      rw [ht, hOldPC, show cpc (p2Index 0) + 4 + d = cpc 75833 + 4 by dsimp [d]; decide, cpc_next]; simp
    exact codeAt 75834 (by decide) t _ hpcT (fetchP2First ⟨1, by decide⟩)
  have hEq := Relocate.spliceHead packedWideCommitImage commitImg d sOld uOld s 1 1 xs hOldHead hNewHead hListOld hListNew
  apply Relocate.continueMoved packedWideCommitImage commitImg d sOld s 2 6 0 fuel _ hEq
  rw [show (2 : Nat) = 2 * 1 + 0 by rfl, pass2_run E 1 0 sOld (by decide) ready 0, map_eq_bind_pure_comp]
  apply bind_congr; intro u
  simp only [execute, pure_bind, Function.comp_apply, Relocate.cutoff, Execution.charge, Nat.add_zero]

private theorem overwrite12 (s : MachineState) (a b : Word) :
    (s.setReg .x12 a).setReg .x12 b = s.setReg .x12 b := by
  cases s
  simp only [MachineState.setReg, MachineState.mk.injEq, true_and, and_true]
  funext r
  by_cases r = .x12 <;> simp_all [beq_iff_eq]

private theorem setReg_comm_10_12 (s : MachineState) (a b : Word) :
    (s.setReg .x10 a).setReg .x12 b = (s.setReg .x12 b).setReg .x10 a := by
  cases s
  simp only [MachineState.setReg, MachineState.mk.injEq, true_and, and_true]
  funext r
  cases r <;> rfl

theorem pass3First (E D fuel : Nat) (s : MachineState)
    (hpc : s.pc = cpc 84028) (hx18 : s.getReg .x18 = wordAddress E) (hx20 : s.getReg .x20 = wordAddress (D - 25))
    (hlo : 32 ≤ E) (hloD : 25 ≤ D) (hhi : E + 65536 ≤ 2 ^ 33) (hhiD : D + 51200 ≤ 2 ^ 33)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 200) (hx13 : s.getReg .x13 = 1) :
    let sOld := ((s.setReg .x10 (wordAddress (E - 32))).setReg .x12 (wordAddress (D - 25))).setPC (cpc (p3Index 0))
    let d := cpc 84028 - cpc (p3Index 0)
    execute commitImg (8 + fuel) s true =
      (do let u ← pass3Loop E D 1 0 sOld
          let e ← execute commitImg fuel (Relocate.shift d u) true
          pure (e.charge 66 2)) := by
  intro sOld d
  have ready : Loop3 sOld E D 0 := ⟨rfl, rfl, rfl, hlo, hloD, hhi, hhiD, hx5, hx11, hx13⟩
  let xs : List Plain := List.ofFn fun j : Fin 5 => pat3 (j.val + 3)
  have hxsLen : xs.length = 5 := List.length_ofFn
  let uOld := p3a sOld
  have hOldPC : uOld.pc = cpc (p3Index 0) + 4 + 4 + 4 := rfl
  have hImm312 : signExtend12 (312 : BitVec 12) = BitVec.ofNat 64 (8 * 39) := by decide
  have hImm56 : signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 (8 * 7) := by decide
  have hImm168 : signExtend12 (168 : BitVec 12) = BitVec.ofNat 64 (8 * 21) := by decide
  have hImm200 : signExtend12 (200 : BitVec 12) = BitVec.ofNat 64 (8 * 25) := by decide
  have hX10Eq : wordAddress (E - 32) + signExtend12 312 = wordAddress (E + 7) := by
    rw [hImm312, address_up]; congr 1; omega
  have hX10New : s.getReg .x18 + signExtend12 56 = wordAddress (E + 7) := by
    rw [hx18, hImm56, address_up]
  have hValid : accessValid (wordAddress (E + 7) + signExtend12 168) 8 = true := by
    rw [hImm168]
    exact word_access (E+7) 21 (by omega)
  let s1 := execInstrBr s (.ADDI .x10 .x18 56)
  let s2 := execInstrBr s1 (.SD .x10 .x10 168)
  let s3 := execInstrBr s2 (.ADDI .x12 .x20 200)
  have hStep1Old : ordinaryStep sOld (.base (.ADDI .x10 .x10 312)) = some (seg1 sOld 312) := rfl
  have hS1Old10 : (seg1 sOld 312).getReg .x10 = wordAddress (E + 7) := by
    change sOld.getReg .x10 + signExtend12 312 = _
    have : sOld.getReg .x10 = wordAddress (E - 32) := rfl
    rw [this, hX10Eq]
  have hStep2Old : ordinaryStep (seg1 sOld 312) (.base (.SD .x10 .x10 168)) =
      some (execInstrBr (seg1 sOld 312) (.SD .x10 .x10 168)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hS1Old10, hValid, ite_true]
  have hOldHead : ∀ f, execute packedWideCommitImage (3 + f) sOld true =
      (do let e ← execute packedWideCommitImage f uOld true; pure (e.charge 3 0)) := fun f => by
    rw [show 3 + f = 1 + (1 + (1 + f)) by omega,
        exec1Step packedWideCommitImage sOld _ _ _ (fetch_p3 0 (by decide) 0 (by decide) sOld rfl) hStep1Old rfl,
        exec1Step packedWideCommitImage _ _ _ _ (fetch_p3 0 (by decide) 1 (by decide) _ (by change cpc (p3Index 0) + 4 = _; rw [cpc_next])) hStep2Old rfl,
        exec1Step packedWideCommitImage _ uOld _ _ (fetch_p3 0 (by decide) 2 (by decide) _ (by change cpc (p3Index 0) + 4 + 4 = _; rw [cpc_next, cpc_next])) rfl rfl]
    simp only [bind_assoc, pure_bind, charge_charge, Nat.reduceAdd]
  have hS1New10 : s1.getReg .x10 = wordAddress (E + 7) := by
    change s.getReg .x18 + signExtend12 56 = _; exact hX10New
  have hStep2New : ordinaryStep s1 (.base (.SD .x10 .x10 168)) = some s2 := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, hS1New10, hValid, ite_true]
    rfl
  have hShiftEq : Relocate.shift d uOld = s3 := by
    -- Show every component of MachineState (regs, mem, pc) is identical
    have hpcEq : (Relocate.shift d uOld).pc = s3.pc := by
      change cpc (p3Index 0) + 4 + 4 + 4 + d = s.pc + 4 + 4 + 4
      rw [hpc]; dsimp [d]; decide
    have hmemEq : (Relocate.shift d uOld).mem = s3.mem := by
      change ((seg1 sOld 312).setMem ((seg1 sOld 312).getReg .x10 + signExtend12 168) ((seg1 sOld 312).getReg .x10)).mem =
        (s1.setMem (s1.getReg .x10 + signExtend12 168) (s1.getReg .x10)).mem
      rw [hS1Old10, hS1New10]; rfl
    have hregs : (Relocate.shift d uOld).regs = s3.regs := by
      funext q
      change (if q == .x12 then wordAddress (D-25) + signExtend12 200 else
          if q == .x10 then wordAddress (E-32) + signExtend12 312 else
          if q == .x12 then wordAddress (D-25) else
          if q == .x10 then wordAddress (E-32) else s.regs q) =
        (if q == .x12 then s.getReg .x20 + signExtend12 200 else
          if q == .x10 then s.getReg .x18 + signExtend12 56 else s.regs q)
      rw [hX10Eq, hX10New, hx20]
      by_cases eq12 : q == .x12 <;> by_cases eq10 : q == .x10 <;> simp [eq12, eq10]
    have extState (a b : MachineState) (hr : a.regs = b.regs) (hm : a.mem = b.mem)
        (hc : a.code = b.code) (hp : a.pc = b.pc) (hcmt : a.committed = b.committed)
        (hv : a.publicValues = b.publicValues) (hi : a.privateInput = b.privateInput)
        (hb : a.inputBufBase = b.inputBufBase) : a = b := by
      cases a; cases b; simp_all
    exact extState _ _ hregs hmemEq rfl hpcEq rfl rfl rfl rfl
  have hNewHead : ∀ f, execute commitImg (3 + f) s true =
      (do let e ← execute commitImg f (Relocate.shift d uOld) true; pure (e.charge 3 0)) := fun f => by
    rw [hShiftEq, show 3 + f = 1 + (1 + (1 + f)) by omega,
        exec1Step commitImg s s1 _ _ (codeAt 84028 (by decide) s _ hpc (fetchP3First ⟨0, by decide⟩)) rfl rfl,
        exec1Step commitImg s1 s2 _ _ (codeAt 84029 (by decide) s1 _ (by change s.pc + 4 = _; rw [hpc, cpc_next]) (fetchP3First ⟨1, by decide⟩)) hStep2New rfl,
        exec1Step commitImg s2 s3 _ _ (codeAt 84030 (by decide) s2 _ (by change s.pc + 4 + 4 = _; rw [hpc, cpc_next, cpc_next]) (fetchP3First ⟨2, by decide⟩)) rfl rfl]
    simp only [bind_assoc, pure_bind, charge_charge, Nat.reduceAdd]
  have hListOld : Listed packedWideCommitImage uOld.pc xs := by
    intro j hj t ht
    have hfj : j < 5 := by simpa [xs] using hj
    have hst := listedOld3 0 1 (by decide) (j + 3) (by simp [stream3]; omega) t (by
      rw [ht, hOldPC, cpc_next, cpc_next, cpc_next, cpc_add, cpc_add]
      apply congrArg cpc; omega)
    simpa [stream3, xs, Nat.mod_eq_of_lt (show j + 3 < 8 by omega)] using hst
  have hListNew : Listed commitImg (uOld.pc + d) xs := by
    intro j hj t ht
    have hfj : j < 5 := by simpa [xs] using hj
    have hpcT : t.pc = cpc (84028 + (j + 3)) := by
      rw [ht, hOldPC, show cpc (p3Index 0) + 4 + 4 + 4 + d = cpc 84028 + 4 + 4 + 4 by dsimp [d]; decide,
          cpc_next, cpc_next, cpc_next, cpc_add]; congr 1; omega
    have hdec := fetchP3First ⟨j + 3, by omega⟩
    have hne0 : j + 3 ≠ 0 := by omega
    have hne2 : j + 3 ≠ 2 := by omega
    simp only [hne0, hne2, ite_false] at hdec
    simpa only [xs, List.getElem_ofFn] using codeAt _ (by omega) t _ hpcT hdec
  have hEq := Relocate.spliceHead packedWideCommitImage commitImg d sOld uOld s 3 3 xs hOldHead hNewHead hListOld hListNew
  rw [hxsLen] at hEq
  apply Relocate.continueMoved packedWideCommitImage commitImg d sOld s 8 66 2 fuel _ hEq
  rw [show (8 : Nat) = 8 * 1 + 0 by rfl, pass3_run E D 1 0 sOld (by decide) ready 0, map_eq_bind_pure_comp]
  apply bind_congr; intro u
  simp only [execute, pure_bind, Function.comp_apply, Relocate.cutoff, Execution.charge, Nat.add_zero]

/-! ### Full 4,096-pair macroblock leaf phase (4 consecutive donor tiles) -/

end CommitGolfCandidate.F64.BFirstPairs
