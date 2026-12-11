import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.GradedFusion.FusionRebuildHead
import CommitGolfCandidate.F64RebuildFrame
import CommitGolfCandidate.F64RowMachine
import CommitGolfCandidate.C3POpenRun

namespace CommitGolfCandidate.F64.GradedRebuild
open CommitGolfCandidate.F64.OpenProgram
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open OpenProgram Reconstruction
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits DetRun ArtifactEncoding.decode

abbrev opImg : Image := CommitGolf.Artifact.submission.image .opening

theorem rebuildHash (o : Oracle) (im : Image) (s : MachineState) (ip src dst : Nat)
    (h : HashInput im s ip src dst) (mask : Bool)
    (short : mask = true → Site im (ip + 1) (.SH .x12 .x0 30)) :
    let steps := if mask then 2 else 1
    let v := if mask then projectReply (o.compression (readBuffer s src 64))
             else o.compression (readBuffer s src 64)
    ∃ t, DetRun o im s steps t (steps + 7) 1 ∧ t.pc = W (4096 + 4 * (ip + steps)) ∧
      (∀ r : Reg, t.getReg r = s.getReg r) ∧ t.mem = (writeBits s (W dst) v).mem := by
  let v0 := o.compression (readBuffer s src 64)
  let a := writeBits s (W dst) v0
  have run : HashEffect o im s a 1 dst v0 := fullHash o h
  have allReg : ∀ r : Reg, a.getReg r = s.getReg r := fun r => writeBits_register s (W dst) v0 r
  have pcA : a.pc = W (4096 + 4 * (ip + 1)) := by
    rw [run.next, h.ipOk, show (4 * 1 : Nat) = 4 by rfl, ← BitVec.ofNat_add]; congr 1 <;> omega
  cases mask with
  | false =>
    exact ⟨a, run.run, pcA, allReg, rfl⟩
  | true =>
    have dstEq : a.getReg .x12 = W dst := (allReg .x12).trans h.output
    have half := halfStep o im a (ip + 1) dst pcA (short rfl) dstEq h.dstAlign h.dstBound
    let t := (a.setHalfword (W (dst + 30)) 0).setPC (a.pc + 4)
    refine ⟨t, run.run.trans half.1, ?_, fun r => (half.2 r).trans (allReg r),
      masked_reply_memory s dst v0 h.dstAlign (h.dstBound.trans (by decide))⟩
    change a.pc + 4 = W (4096 + 4 * (ip + 2))
    rw [pcA, show (4 : Word) = W 4 by rfl, ← BitVec.ofNat_add]; congr 1 <;> omega

private theorem allListed : Listed opImg 12697 (ops .B) := by
  intro j hj t ip
  have bound := (OpenProgram.layout .B).2.2
  exact (show fetch opImg t = some (.base (ops .B)[j]) by
    simpa only [expected, List.getElem?_eq_getElem hj, Option.getD_some] using trialFetchB j (by omega) t ip)

theorem batchListed : Listed opImg 12707 (batchBody .B) := by
  have allOps := allListed
  simp only [ops, List.append_assoc] at allOps
  have bodySites := (listedAppend (listedAppend allOps).2).1
  simpa only [(OpenProgram.layout .B).1] using bodySites

theorem exitJumpSite :
    Site opImg 12959 (.JAL .x0 (BitVec.ofInt 21 (4 * ((Rung.B.inverseStart : Int) - (Rung.B.rebuildStart + 262 : Nat))))) := by
  intro s ip
  exact trialFetchB 262 (by decide) s ip

private theorem andi_mask64 (idx : Nat) (h : idx < 2 ^ 24) :
    W idx &&& signExtend12 4032 = W (64 * (idx / 64)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : signExtend12 (4032 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 64) := by decide
  rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  by_cases small : i < 6
  · have b1 : (2 ^ 64 - 64).testBit i = false := by interval_cases i <;> decide
    have b2 : (64 * (idx / 64)).testBit i = false := by
      rw [show 64 * (idx / 64) = (idx / 64) <<< 6 by rw [Nat.shiftLeft_eq]; ring,
          Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
    simp only [hi, decide_true, Bool.true_and, b1, Bool.and_false, b2]
  · have b1 : (2 ^ 64 - 64).testBit i = true := by
      have : i < 64 := hi
      interval_cases i <;> decide
    have b2 : (64 * (idx / 64)).testBit i = idx.testBit i := by
      rw [show 64 * (idx / 64) = (idx >>> 6) <<< 6 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; ring,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.true_and,
          show 6 + (i - 6) = i by omega]
    simp only [hi, decide_true, Bool.true_and, b1, Bool.and_true, b2]

private theorem slli5_mul32 (n : Nat) (h : n < 2 ^ 24) :
    W n <<< (5 : BitVec 6).toNat = W (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, W, BitVec.toNat_ofNat]
  change ((n % 2^64) <<< 5) % 2^64 = (32*n) % 2^64
  rw [Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.shiftLeft_eq]
  exact congrArg (fun x : Nat => x % 2^64) (Nat.mul_comm n 32)

theorem srli1_levelBytes (g h : Nat) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) :
    W (levelBytes g (h - 1)) >>> (1 : BitVec 6).toNat = W (levelBytes g h) := by
  apply BitVec.eq_of_toNat_eq
  have b1 : levelBytes g (h - 1) < 2 ^ 64 := by
    interval_cases h <;> norm_num [levelBytes, LENGTH, LOG_LENGTH] <;> omega
  have b2 : levelBytes g h < 2 ^ 64 := by
    interval_cases h <;> norm_num [levelBytes, LENGTH, LOG_LENGTH] <;> omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2]
  change levelBytes g (h - 1) >>> 1 = levelBytes g h
  rw [Nat.shiftRight_eq_div_pow]
  interval_cases h <;> norm_num [levelBytes, LENGTH, LOG_LENGTH] <;> omega

theorem headerKeep (s : MachineState) : KeptRegs s (Straight.states s (header .B) 10) := by
  intro q hq
  cases q <;> simp_all [Straight.states, header, idxReg, execInstrBr,
    TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]

theorem addPC {s : MachineState} {ip : Nat} (p : s.pc = pc ip) (k : Nat) :
    s.pc + W (4 * k) = pc (ip + k) := by
  rw [p]; unfold pc; rw [← BitVec.ofNat_add]; congr 1 <;> omega

theorem stepCoords (o : Oracle) (s : MachineState) (iter idx : Nat)
    (hpc : s.pc = pc 12707) (hiter : iter < 2 ^ 24) (hidx : idx < 2 ^ 24)
    (hx14 : s.getReg .x14 = W (8187289632 + 8 * iter))
    (hx30 : s.getReg .x30 = 200) (hx31 : s.getReg .x31 = 4831843072)
    (hmem : readBuffer s (8187289632 + 8 * iter) 8 = W idx)
    (code : Listed opImg 12707 coords) :
    let g := idx / 64
    let t := Straight.states s coords 7
    DetRun o opImg s 7 t 10 0 ∧ t.pc = pc 12714 ∧ t.mem = s.mem ∧
      t.getReg .x7 = W (pairSource (32 * g) + 400) ∧
      t.getReg .x28 = W (levelBytes g 0) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x29 → t.getReg q = s.getReg q) := by
  intro g t
  have ea : s.getReg .x14 + signExtend12 0 = W (8187289632 + 8 * iter) := by
    rw [hx14]; simp [signExtend12]
  have av : accessValid (s.getReg .x14 + signExtend12 0) 8 = true := by
    rw [ea]
    have lt : 8187289632 + 8 * iter < 2 ^ 64 := by omega
    have al : (8187289632 + 8 * iter) % 8 = 0 := by omega
    have bd : 8187289632 + 8 * iter + 8 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, al, bd, decide_true, Bool.and_self]
  have loaded : s.getMem (s.getReg .x14 + signExtend12 0) = W idx := by
    rw [ea]
    have rw1 := read_one_word s (1023411204 + iter)
    unfold memoryView wordAddress at rw1
    rw [show 8 * (1023411204 + iter) = 8187289632 + 8 * iter by omega] at rw1
    exact rw1.symm.trans hmem
  have run := Straight.linear o opImg s coords
    (fun i hi => by
      change i < 7 at hi
      have ip : (Straight.states s coords i).pc = W (4096 + 4 * (12707 + i)) := by
        interval_cases i <;> simp [Straight.states, coords, execInstrBr, hpc, pc] <;> rfl
      exact code i hi _ ip)
    (fun i hi => by
      change i < 7 at hi
      interval_cases i
      · simp only [Straight.states, coords, List.take, List.foldl, ordinaryStep, memoryArgumentsValid, memAccess,
          List.getElem_cons_zero, av, ite_true]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  have hprice : Straight.price coords = 10 := by decide
  rw [hprice] at run
  have hpc' : t.pc = pc 12714 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = pc 12714
    rw [hpc]; rfl
  have hmem' : t.mem = s.mem := rfl
  have hx7 : t.getReg .x7 = W (pairSource (32 * g) + 400) := by
    simp only [t, Straight.states, coords, List.take, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self,
      loaded, hx30, hx31]
    rw [andi_mask64 idx hidx]
    change W 4831843072 + W (64 * g) * W 200 = W (pairSource (32 * g) + 400)
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1; unfold pairSource tdBase replyOffset; omega
  have hx28 : t.getReg .x28 = W (levelBytes g 0) := by
    simp only [t, Straight.states, coords, List.take, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self,
      loaded]
    rw [andi_mask64 idx hidx]
    have h64 : 64 * g < 2 ^ 24 := by dsimp [g]; omega
    rw [slli5_mul32 (64 * g) h64]
    have hlui : BitVec.signExtend 64 ((131072 : BitVec 20) ++ (0#12 : BitVec 12)) = W (32 * LENGTH) := by decide
    change W (32 * (64 * g)) + BitVec.signExtend 64 ((131072 : BitVec 20) ++ (0#12 : BitVec 12)) = W (levelBytes g 0)
    rw [hlui, ← BitVec.ofNat_add]
    congr 1; unfold levelBytes LENGTH LOG_LENGTH; omega
  have hkeep : ∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x29 → t.getReg q = s.getReg q := by
    intro q h6 h7 h28 h29
    cases q <;> simp_all [t, Straight.states, coords, List.take, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  exact ⟨run, hpc', hmem', hx7, hx28, hkeep⟩

theorem disp1 (j : Nat) (hj : j < 32) :
    signExtend12 (BitVec.ofNat 12 (400 * (j % 6)) - 400) = W (400 * (j % 6)) - W 400 := by
  have hm : j % 6 < 6 := Nat.mod_lt j (by decide)
  generalize j % 6 = r at hm
  interval_cases r <;> decide

theorem dispHi (j : Nat) (hj : j < 16) :
    signExtend12 (BitVec.ofNat 12 (64 * j)) = W (64 * j) := by
  interval_cases j <;> decide

theorem dstOff (j : Nat) (hj : j < 32) :
    signExtend12 (BitVec.ofNat 12 (32 * j)) = W (32 * j) := by
  interval_cases j <;> decide

end CommitGolfCandidate.F64.GradedRebuild
