import CommitGolfCandidate.RungAProgram
import CommitGolfCandidate.RungABoundaryFacts
import CommitGolfCandidate.RDOpenCopy
import CommitGolfCandidate.RDOpenCover
import CommitGolfCandidate.RDOpenHash
import CommitGolfCandidate.RungACells
import CommitGolfCandidate.RDOpenOrd
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree NRegs number alu aluGet aluKeep)
open S4.Machine (W Code Runs Safe Moved copyDword indexBase proofBase valueBase)
open S4.Open (indices)
open Late (pcAt rowBase rowAddress nodeAddress levelCount)

def fastBaseRegs (k r : Nat) : NRegs
  | .x0 | .x5 | .x13 => some 0
  | .x1 => some (tdAddress + Late.levelOffset 2)
  | .x2 => some 68719454832
  | .x3 => some 3
  | .x4 => some 174762
  | .x8 => some tdAddress
  | .x9 => some (indexBase + 8 * r)
  | .x11 => some 96
  | .x14 => some valueBase
  | .x15 => some proofBase
  | .x16 => some k
  | .x17 => some 17179869184
  | .x18 => some (k * 2^3 + indexBase)
  | .x23 => some (tdAddress + Late.levelOffset 3)
  | .x24 => some rowBase
  | .x25 => some (tdAddress + Late.levelOffset 4)
  | .x26 => some (rowBase + 120)
  | .x27 => some (tdAddress + Late.levelOffset 5)
  | .x28 => some 8832
  | .x30 => some 276
  | .x31 => some (tdAddress + Late.levelOffset 1)
  | _ => none

def fastLoaded (k r i : Nat) : NRegs := fun q => if q = .x19 then some i else fastBaseRegs k r q
def fastPreRegs (k r i : Nat) : NRegs := fun q => match q with
  | .x22 => some (i / 3) | .x7 => some (276 * (i / 3)) | _ => fastLoaded k r i q
def fastParRegs (k r i : Nat) : NRegs := fun q => if q = .x6 then some (60 * (i / 3 % 2)) else fastPreRegs k r i q
def fastCopyRegs (k r i : Nat) : NRegs := fun q => match q with
  | .x22 => some (i / 3) | .x20 => some (triple (i / 3) - 120) | .x21 => some (tdAddress + 96 * (i / 3))
  | _ => fastBaseRegs k r q
def fastAfterCopy (k r i : Nat) : NRegs := fun q => if q = .x22 then some (i / 3) else fastBaseRegs k r q

def levelShift : Nat → Nat | 1 => 1536 | 2 => 768 | 3 => 384 | 4 => 192 | _ => 96
def fastCellRegs (k r g h n : Nat) : NRegs := fun q => match q with
  | .x6 => some g
  | .x19 => some (levelShift h * g)
  | .x10 => some (Opener.source h (baseIndex g h + n))
  | .x12 => some (nodeAddress h (baseIndex g h + n))
  | _ => fastBaseRegs k r q

def fastInitOps : List Op := [
  .pos .x11 .x0 96,
  .pos .x13 .x0 0,
  .hi .x24 352,
  .pos .x24 .x24 1,
  .shl .x24 .x24 12,
  .pos .x24 .x24 32,
  .pos .x26 .x24 120,
  .pos .x3 .x0 3,
  .pos .x30 .x0 276,
  .hi .x28 2,
  .pos .x28 .x28 640,
  .hi .x4 43,
  .neg .x4 .x4 1366,
  .hi .x31 131072,
  .pos .x31 .x31 64,
  .add .x31 .x8 .x31,
  .hi .x1 196608,
  .pos .x1 .x1 96,
  .add .x1 .x8 .x1,
  .hi .x23 229376,
  .pos .x23 .x23 160,
  .add .x23 .x8 .x23,
  .hi .x25 245760,
  .pos .x25 .x25 192,
  .add .x25 .x8 .x25,
  .hi .x27 253952,
  .pos .x27 .x27 256,
  .add .x27 .x8 .x27]

theorem fastInitSite : Site 69427 fastInitOps 28 28 := by decide +kernel
theorem fastInitOK (k : Nat) :
    let a := finalRegs (abi k) initOps
    okList a fastInitOps ∧ Includes (fastBaseRegs k 0) (finalRegs a fastInitOps) := by
  constructor
  · simp [fastInitOps, initOps, abi, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number,
      tdAddress, indexBase, proofBase, valueBase, rowBase] <;> decide
  · intro reg n e; cases reg <;>
      simp_all [fastBaseRegs, fastInitOps, initOps, abi, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number,
        tdAddress, indexBase, proofBase, valueBase, rowBase, Late.levelOffset, S4.layerOffset, S4.rowCount, S4.radix, S4.width, S4.span, LENGTH, LOG_LENGTH]

private theorem fastIndexLoad (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br : r < ps.card)
    (s : MachineState) (C : Cover) (mem : Opener.View o td ps C s) (ag : Agree (fastBaseRegs ps.card r) s)
    (pc : s.pc = pcAt 69455) :
    let i := S4.recordIndex ps r
    let t := alu s .x19 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc = pcAt 69456 ∧ t.mem = s.mem ∧ Agree (fastLoaded ps.card r i.val) t := by
  intro i t
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have ptr := ag .x9 (indexBase + 8 * r) rfl
  have ld := R4b.justLoad s .x19 .x9 0 (indexBase + 8 * r) (by rw [ptr]; exact BitVec.add_zero _)
    ⟨by unfold indexBase; change _ ≤ 68719476736; omega, by unfold indexBase; omega⟩
  rw [mem.index r br] at ld
  have got := ld.exec 69455 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 69455 [.LD .x19 .x9 0]))
  refine ⟨liftRun o got.1, got.2, rfl, ?_⟩
  intro reg n h; unfold fastLoaded at h; split at h
  next eq => subst reg; cases h; exact aluGet _ _ _ (by decide)
  next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)

def fastCopyPre : List Op := [.div .x22 .x19 .x3, .mul .x7 .x22 .x30]
theorem fastCopyPreSite : Site 69456 fastCopyPre 2 8 := by decide +kernel
theorem fastCopyPreFacts (k r i : Nat) (bi : i < 16777216) :
    okList (fastLoaded k r i) fastCopyPre ∧ Includes (fastPreRegs k r i) (finalRegs (fastLoaded k r i) fastCopyPre) := by
  constructor
  · simp [fastCopyPre, fastLoaded, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number] <;> omega
  · intro q v e; cases q <;> simp [fastCopyPre, fastPreRegs, fastLoaded, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at e ⊢ <;> omega

private theorem mask1 (n : Nat) : (W n &&& 1#64) = W (n % 2) := by
  change (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2^1 - 1)) = _
  rw [← BitVec.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask60 (n : Nat) : ((0#64 - W (n % 2)) &&& signExtend12 60) = W (60 * (n % 2)) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with e | e <;> rw [e] <;> decide

private theorem parity60 (o : Oracle) (s : MachineState) (k r i : Nat)
    (pc : s.pc = pcAt 69458) (a : Agree (fastPreRegs k r i) s) :
    ∃ t, DetRun o image s 3 t 3 0 ∧ t.pc = pcAt 69461 ∧ t.mem = s.mem ∧ Agree (fastParRegs k r i) t := by
  let s1 := alu s .x6 (W (i / 3 % 2))
  have r1 : DetRun o image s 1 s1 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening 69458 (by decide) s pc).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening 69458 (.ANDI .x6 .x22 1))))
    change some (alu s .x6 (s.getReg .x22 &&& 1#64)) = some s1
    rw [a .x22 _ rfl, mask1]
  have pc1 : s1.pc = pcAt (69458 + 1) := (congrArg (· + 4) pc).trans (Late.pc_succ _).symm
  let s2 := alu s1 .x6 (0#64 - W (i / 3 % 2))
  have r2 : DetRun o image s1 1 s2 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (69458 + 1) (by decide) s1 pc1).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening (69458 + 1) (.SUB .x6 .x0 .x6))))
    change some (alu s1 .x6 (s1.getReg .x0 - s1.getReg .x6)) = some s2
    have z0 : s1.getReg .x0 = 0#64 := rfl
    have z6 : s1.getReg .x6 = W (i / 3 % 2) := aluGet _ _ _ (by decide)
    rw [z0, z6]
  have pc2 : s2.pc = pcAt (69458 + 2) := (congrArg (· + 4) pc1).trans (Late.pc_succ _).symm
  let s3 := alu s2 .x6 (W (60 * (i / 3 % 2)))
  have r3 : DetRun o image s2 1 s3 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (69458 + 2) (by decide) s2 pc2).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening (69458 + 2) (.ANDI .x6 .x6 60))))
    change some (alu s2 .x6 (s2.getReg .x6 &&& signExtend12 60)) = some s3
    have z6 : s2.getReg .x6 = 0#64 - W (i / 3 % 2) := aluGet _ _ _ (by decide)
    rw [z6, mask60]
  have pc3 : s3.pc = pcAt 69461 := (congrArg (· + 4) pc2).trans (Late.pc_succ _).symm
  refine ⟨s3, (r1.trans r2).trans r3, pc3, rfl, ?_⟩
  intro q v h; unfold fastParRegs at h; split at h
  next eq => subst q; cases h; exact aluGet _ _ _ (by decide)
  next ne =>
    have k3 := aluKeep s2 .x6 (W (60 * (i / 3 % 2))) q (Ne.symm ne)
    have k2 := aluKeep s1 .x6 (0#64 - W (i / 3 % 2)) q (Ne.symm ne)
    have k1 := aluKeep s .x6 (W (i / 3 % 2)) q (Ne.symm ne)
    exact (k3.trans (k2.trans k1)).trans (a _ _ h)

def fastCopyPost : List Op := [.sub .x7 .x7 .x6, .add .x20 .x24 .x7, .shl .x6 .x22 5, .shl .x7 .x22 6, .add .x7 .x6 .x7, .add .x21 .x8 .x7]
theorem fastCopyPostSite : Site 69461 fastCopyPost 6 6 := by decide +kernel
theorem fastCopyPostFacts (k r i : Nat) (bi : i < 16777216) :
    okList (fastParRegs k r i) fastCopyPost ∧ Includes (fastCopyRegs k r i) (finalRegs (fastParRegs k r i) fastCopyPost) := by
  constructor
  · simp [fastCopyPost, fastParRegs, fastPreRegs, fastLoaded, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro q v e; cases q <;>
      simp [fastCopyPost, fastCopyRegs, fastParRegs, fastPreRegs, fastLoaded, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, triple, rowBase, tdAddress] at e ⊢ <;> omega

private theorem fastCopyRom : ∀ j : Fin 12,
    S4.Machine.stands .opening (69467 + 2 * j.val) (copyLoad j) ∧
    S4.Machine.stands .opening (69467 + 2 * j.val + 1) (copyStore j) ∧
    signExtend12 (BitVec.ofNat 12 (120 + 8 * j.val)) = W (120 + 8 * j.val) ∧
    signExtend12 (BitVec.ofNat 12 (8 * j.val)) = W (8 * j.val) := by decide +kernel

private theorem fastWordRun (s : MachineState) (j : Fin 12) (src dst : Nat)
    (ip : s.pc = pcAt (69467 + 2 * j.val)) (rp : s.getReg .x20 = W src) (wp : s.getReg .x21 = W dst)
    (sr : Safe (src + 120 + 8 * j.val) 8) (dr : Safe (dst + 8 * j.val) 8) :
    ∃ u, Runs .opening s u 2 2 ∧ u.pc = pcAt (69467 + 2 * (j.val + 1)) ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧
      Moved s u (src + 120 + 8 * j.val) (dst + 8 * j.val) 8 := by
  obtain ⟨enc1, enc2, ia, ib⟩ := fastCopyRom j
  let t := execInstrBr s (copyLoad j)
  let u := execInstrBr t (copyStore j)
  have a : s.getReg .x20 + signExtend12 (BitVec.ofNat 12 (120 + 8 * j.val)) = W (src + 120 + 8 * j.val) := by
    rw [rp, ia, ← BitVec.ofNat_add, Nat.add_assoc]
  have b : t.getReg .x21 + signExtend12 (BitVec.ofNat 12 (8 * j.val)) = W (dst + 8 * j.val) := by
    change s.getReg .x21 + _ = _; rw [wp, ib, ← BitVec.ofNat_add]
  have first : Runs .opening s t 1 1 := by
    apply S4.Machine.one (by change 69467 + 2 * j.val < 69884; have := j.isLt; omega) ip _ (S4.Machine.stood enc1)
    have safe : memoryArgumentsValid s (copyLoad j) = true := by change accessValid _ 8 = true; rw [a]; exact sr.valid
    change (if memoryArgumentsValid s _ then some t else none) = some t; rw [if_pos safe]
  have pc1 : t.pc = pcAt (69467 + 2 * j.val + 1) := (congrArg (· + 4) ip).trans (Late.pc_succ _).symm
  have last : Runs .opening t u 1 1 := by
    apply S4.Machine.one (by change 69467 + 2 * j.val + 1 < 69884; have := j.isLt; omega) pc1 _ (S4.Machine.stood enc2)
    have safe : memoryArgumentsValid t (copyStore j) = true := by change accessValid _ 8 = true; rw [b]; exact dr.valid
    change (if memoryArgumentsValid t _ then some u else none) = some u; rw [if_pos safe]
  have data : t.getReg .x29 = s.getMem (W (src + 120 + 8 * j.val)) := by
    change (s.setReg .x29 (s.getMem _)).getReg .x29 = _
    rw [MachineState.getReg_setReg_eq (by decide : Reg.x29 ≠ .x0), a]
  have mem : u.mem = (copyDword s (src + 120 + 8 * j.val) (dst + 8 * j.val)).mem := by
    change (t.setMem (t.getReg .x21 + _) (t.getReg .x29)).mem = _; rw [data, b]; rfl
  have inc : u.pc = pcAt (69467 + 2 * j.val + 1 + 1) := (congrArg (· + 4) pc1).trans (Late.pc_succ _).symm
  refine ⟨u, first.trans last, inc.trans (congrArg pcAt (by omega)), ?_,
    (S4.Machine.movedDword s _ _ (dr.1.trans (by decide)) sr.2 dr.2).congr rfl mem⟩
  intro q ne; dsimp only [u, t, copyStore, copyLoad, execInstrBr, MachineState.getReg_setPC]
  cases q <;> first | rfl | contradiction

private theorem fastCopyRun (o : Oracle) (s : MachineState) (i : Index)
    (pc : s.pc = pcAt 69467) (src : s.getReg .x20 = W (triple (i.val / 3) - 120))
    (dst : s.getReg .x21 = W (tdAddress + 96 * (i.val / 3))) :
    ∃ u, DetRun o image s 24 u 24 0 ∧ u.pc = pcAt 69491 ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧
      Moved s u (triple (i.val / 3)) (tdAddress + 96 * (i.val / 3)) 96 := by
  let a := triple (i.val / 3)
  let b := tdAddress + 96 * (i.val / 3)
  have bound : i.val < 16777216 := i.isLt
  have ra : 5905584160 ≤ a ∧ a + 96 ≤ 7650410528 ∧ a % 8 = 0 := by dsimp [a, triple, rowBase]; omega
  have rb : 4294971424 ≤ b ∧ b + 96 ≤ 4831842400 ∧ b % 8 = 0 := by dsimp [b, tdAddress]; omega
  have eq : a - 120 + 120 = a := by omega
  have chain (k : Nat) (bk : k ≤ 12) : ∃ u, Runs .opening s u (2 * k) (2 * k) ∧
      u.pc = pcAt (69467 + 2 * k) ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧ Moved s u a b (8 * k) := by
    induction k with
    | zero => exact ⟨s, Runs.refl .opening s, pc, fun _ _ => rfl, Moved.empty s a b⟩
    | succ k ih =>
      obtain ⟨v, go, ip, regs, prior⟩ := ih (by omega)
      let j : Fin 12 := ⟨k, by omega⟩
      have sr : Safe (a - 120 + 120 + 8 * j.val) 8 := ⟨by change _ ≤ 68719476736; dsimp [j]; omega, by dsimp [j]; omega⟩
      have dr : Safe (b + 8 * j.val) 8 := ⟨by change _ ≤ 68719476736; dsimp [j]; omega, by dsimp [j]; omega⟩
      obtain ⟨u, step, ip', r, m⟩ := fastWordRun v j (a - 120) b ip ((regs _ (by decide)).trans src) ((regs _ (by decide)).trans dst) sr dr
      rw [eq] at m
      have together := prior.append m (by dsimp [j] at *; omega) (Or.inr (by dsimp [j] at *; omega))
      exact ⟨u, by simpa only [Nat.mul_succ] using go.trans step, ip', fun q n => (r q n).trans (regs q n), by simpa only [Nat.mul_succ] using together⟩
  obtain ⟨u, go, ip, ag, m⟩ := chain 12 le_rfl
  exact ⟨u, liftRun o go, ip, ag, m⟩

private theorem fastCopyHead (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (i : Index) (C : Cover) (r : Nat)
    (s : MachineState) (pc : s.pc = pcAt 69456) (ag : Agree (fastLoaded ps.card r i.val) s)
    (v : Opener.View o td ps C s) :
    ∃ u, DetRun o image s 35 u 41 0 ∧ u.pc = pcAt 69491 ∧ Agree (fastAfterCopy ps.card r i.val) u ∧
      Opener.View o td ps (Opener.copied C i) u := by
  obtain ⟨ok1, f1⟩ := fastCopyPreFacts ps.card r i.val i.isLt
  obtain ⟨a, x, pa, ma, ra, _⟩ := arithRun o _ _ _ _ _ s pc ag ok1 fastCopyPreSite
  obtain ⟨b, y, pb, mb, rb⟩ := parity60 o a ps.card r i.val pa (Agree.weaken ra f1)
  obtain ⟨ok2, f2⟩ := fastCopyPostFacts ps.card r i.val i.isLt
  obtain ⟨c, z, pc', mc, rc, _⟩ := arithRun o _ _ _ _ _ b pb rb ok2 fastCopyPostSite
  have cc := Agree.weaken rc f2
  obtain ⟨u, move, ip, regs, m⟩ := fastCopyRun o c i pc' (cc .x20 _ rfl) (cc .x21 _ rfl)
  refine ⟨u, ((x.trans y).trans z).trans move, ip, ?_, ((v.same (mc.trans (mb.trans ma))).copied i m)⟩
  intro q n h
  have ne : q ≠ .x29 := by rintro rfl; cases h
  apply (regs _ ne).trans
  apply cc
  cases q <;> first | exact h | contradiction

def fastOneHead : List Op := [.shr .x6 .x22 5, .shl .x7 .x6 9, .shl .x19 .x6 10, .add .x19 .x19 .x7, .add .x12 .x31 .x19, .mul .x7 .x6 .x28, .add .x10 .x26 .x7]
theorem fastOneHeadSite : Site 69491 fastOneHead 7 10 := by decide +kernel
theorem fastOneHeadFacts (k r i : Nat) (bi : i < 16777216) :
    okList (fastAfterCopy k r i) fastOneHead ∧
    Includes (fastCellRegs k r (i / 96) 1 0) (finalRegs (fastAfterCopy k r i) fastOneHead) := by
  constructor
  · simp [fastOneHead, fastAfterCopy, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro q v e; cases q <;>
      simp [fastOneHead, fastCellRegs, levelShift, Opener.source, baseIndex, sizeAt, slots, depth,
        fastAfterCopy, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, triple, rowBase, tdAddress, nodeAddress, Late.gapOffset, S4.radix] at e ⊢ <;> omega

def stepOps (h n : Nat) : List Op :=
  [.pos .x10 .x10 (if h = 1 then (if n % 2 = 0 then 216 else 336) else 96),
   .pos .x12 .x12 (if n % 2 = 0 then 32 else 64)]

private theorem stepFacts (k r g h n : Nat) (bh1 : 1 ≤ h) (bh5 : h ≤ 5) :
    okList (fastCellRegs k r g h n) (stepOps h n) ∧
    Includes (fastCellRegs k r g h (n + 1)) (finalRegs (fastCellRegs k r g h n) (stepOps h n)) := by
  interval_cases h
  all_goals
    constructor
    · simp [stepOps, fastCellRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number]; split_ifs <;> omega
    · intro q v e; cases q <;>
        simp [stepOps, fastCellRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number,
          Opener.source, baseIndex, sizeAt, slots, depth, leaves, triple, rowAddress, nodeAddress, Late.gapOffset, S4.radix] at e ⊢ <;> (try split_ifs at *) <;> omega

def baseRegH : Nat → Reg | 2 => .x1 | 3 => .x23 | 4 => .x25 | _ => .x27
def transOps (hNext negOff : Nat) : List Op :=
  [.neg .x10 .x12 negOff, .shr .x19 .x19 1, .add .x12 (baseRegH hNext) .x19]

private theorem transFacts (k r g h lastN negOff : Nat) (bg : g ≤ 174762) (bh1 : 1 ≤ h) (bh4 : h ≤ 4)
    (hoff : nodeAddress h (baseIndex g h + lastN) = rowAddress h (baseIndex g (h + 1)) + negOff)
    (hneg : 0 < negOff ∧ negOff ≤ 2048) :
    okList (fastCellRegs k r g h lastN) (transOps (h + 1) negOff) ∧
    Includes (fastCellRegs k r g (h + 1) 0) (finalRegs (fastCellRegs k r g h lastN) (transOps (h + 1) negOff)) := by
  have hx10 : nodeAddress h (baseIndex g h + lastN) - negOff = rowAddress h (baseIndex g (h + 1)) := by omega
  interval_cases h
  all_goals
    constructor
    · simp [transOps, baseRegH, fastCellRegs, levelShift, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
      refine ⟨⟨hneg.1, hneg.2, ?_⟩, by omega⟩
      rw [hoff]; omega
    · intro q v e; cases q <;>
        simp [transOps, baseRegH, fastCellRegs, levelShift, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number,
          Opener.source, hx10] at e ⊢ <;>
        first | exact e | ((try simp [tdAddress, nodeAddress, Late.gapOffset, baseIndex, sizeAt, slots, depth, leaves, S4.radix] at e ⊢); omega)

private theorem closeBank (C : Cover) (g h m : Nat) (hm : m ≤ sizeAt h)
    (done_ : m < sizeAt h → levelCount h ≤ baseIndex g h + m) :
    ∀ u v, bank C g h m u v ↔ bank C g (h + 1) 0 u v := by
  have pad (d : Nat) (hd : m + d ≤ sizeAt h) : ∀ u v, bank C g h m u v ↔ bank C g h (m + d) u v := by
    induction d with
    | zero => intro u v; rfl
    | succ d ih =>
      intro u v
      exact (ih (by omega) u v).trans (skipped (by have := done_ (by omega); omega) u v)
  intro u v
  have full := pad (sizeAt h - m) (by omega) u v
  rw [Nat.add_sub_of_le hm] at full
  exact full.trans nextBank

def cellStride (h : Nat) := if h = 1 then 3 else 4
def cellCyc (h : Nat) := if h = 1 then 10 else 11
def lastLen (h : Nat) := if h = 1 then 1 else 2
def lastCyc (h : Nat) := if h = 1 then 8 else 9

def LevelRom (p0 h m : Nat) : Prop :=
  (∀ j : Fin (m - 1),
    hashSite (p0 + cellStride h * j.val) h ∧
    Site (p0 + cellStride h * j.val + lastLen h) (stepOps h j.val) 2 2) ∧
  hashSite (p0 + cellStride h * (m - 1)) h
instance (p0 h m : Nat) : Decidable (LevelRom p0 h m) := inferInstanceAs (Decidable (_ ∧ _))

private theorem runLevel (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover)
    (k r g h m p0 : Nat) (bh1 : 1 ≤ h) (bh5 : h ≤ 5) (hmpos : 0 < m) (hm : m ≤ sizeAt h)
    (hreal : baseIndex g h + (m - 1) < levelCount h)
    (hdone : m < sizeAt h → levelCount h ≤ baseIndex g h + m)
    (rom : LevelRom p0 h m)
    (s : MachineState) (pc : s.pc = pcAt p0) (ag : Agree (fastCellRegs k r g h 0) s)
    (view : Opener.View o td ps (bank C g h 0) s) :
    let st := cellStride h * (m - 1) + lastLen h
    let cy := cellCyc h * (m - 1) + lastCyc h
    ∃ u, DetRun o image s st u cy m ∧ u.pc = pcAt (p0 + st) ∧
      Agree (fastCellRegs k r g h (m - 1)) u ∧ Opener.View o td ps (bank C g (h + 1) 0) u := by
  intro st cy
  have hlen : hashLength h = lastLen h := by interval_cases h <;> rfl
  have hcyc : hashCycles h = lastCyc h := by interval_cases h <;> rfl
  have hstr : lastLen h + 2 = cellStride h := by interval_cases h <;> rfl
  have hcc : lastCyc h + 2 = cellCyc h := by interval_cases h <;> rfl
  have loop (j : Nat) (hj : j ≤ m - 1) :
      ∃ u, DetRun o image s (cellStride h * j) u (cellCyc h * j) j ∧
        u.pc = pcAt (p0 + cellStride h * j) ∧ Agree (fastCellRegs k r g h j) u ∧
        Opener.View o td ps (bank C g h j) u := by
    induction j with
    | zero =>
      simpa only [Nat.mul_zero, Nat.add_zero] using ⟨s, DetRun.refl o image s, pc, ag, view⟩
    | succ j ih =>
      have jlt : j < m - 1 := by omega
      obtain ⟨a, pre, pa, ra, va⟩ := ih jlt.le
      obtain ⟨hs, ss⟩ := rom.1 ⟨j, jlt⟩
      obtain ⟨b, call, pb, rb, vb⟩ := Opener.hash g h j (p0 + cellStride h * j) (by omega) (by omega)
        (by omega) (by omega) va pa hs (ra .x5 0 rfl) (ra .x11 96 rfl) (ra .x13 0 rfl) (ra .x10 _ rfl) (ra .x12 _ rfl)
      rw [hlen, hcyc] at call; rw [hlen] at pb
      have agB : Agree (fastCellRegs k r g h j) b := fun q x eq => (rb q).trans (ra _ _ eq)
      obtain ⟨okS, incS⟩ := stepFacts k r g h j bh1 bh5
      obtain ⟨u, bump, pu, mu, ru, _⟩ := arithRun o _ 2 2 _ _ b pb agB okS ss
      have stepRun := pre.trans (call.trans bump)
      change DetRun o image s (cellStride h * j + (lastLen h + 2)) u (cellCyc h * j + (lastCyc h + 2)) (j + 1 + 0) at stepRun
      rw [hstr, hcc] at stepRun
      refine ⟨u, by simpa only [Nat.mul_succ, Nat.add_zero] using stepRun, ?_, Agree.weaken ru incS, vb.same mu⟩
      exact pu.trans (congrArg pcAt (by rw [Nat.mul_succ, ← hstr]; omega))
  obtain ⟨a, pre, pa, ra, va⟩ := loop (m - 1) le_rfl
  obtain ⟨u, last, pu, ru, vu⟩ := Opener.hash g h (m - 1) (p0 + cellStride h * (m - 1)) (by omega) (by omega)
    (by omega) hreal va pa rom.2 (ra .x5 0 rfl) (ra .x11 96 rfl) (ra .x13 0 rfl) (ra .x10 _ rfl) (ra .x12 _ rfl)
  rw [hlen, hcyc] at last; rw [hlen] at pu
  have agU : Agree (fastCellRegs k r g h (m - 1)) u := fun q x eq => (ru q).trans (ra _ _ eq)
  have finRun := pre.trans last
  have m1 : m - 1 + 1 = m := by omega
  rw [m1] at vu
  refine ⟨u, ?_, pu.trans (congrArg pcAt (by dsimp [st]; omega)), agU, vu.equiv (closeBank C g h m hm hdone)⟩
  simpa only [st, cy, m1] using finRun

-- Interior ROM & transition sites (g < 174762, m = [32, 16, 8, 4, 2])
private theorem intRom1 : LevelRom 69500 1 32 := by decide +kernel
private theorem intRom2 : LevelRom 69597 2 16 := by decide +kernel
private theorem intRom3 : LevelRom 69662 3 8 := by decide +kernel
private theorem intRom4 : LevelRom 69695 4 4 := by decide +kernel
private theorem intRom5 : LevelRom 69712 5 2 := by decide +kernel
private theorem intTrans2 : Site 69594 (transOps 2 1472) 3 3 := by decide +kernel
private theorem intTrans3 : Site 69659 (transOps 3 704) 3 3 := by decide +kernel
private theorem intTrans4 : Site 69692 (transOps 4 320) 3 3 := by decide +kernel
private theorem intTrans5 : Site 69709 (transOps 5 128) 3 3 := by decide +kernel

-- Ragged ROM & transition sites (g = 174762, m = [22, 11, 6, 3, 2])
private theorem ragRom1 : LevelRom 69727 1 22 := by decide +kernel
private theorem ragRom2 : LevelRom 69794 2 11 := by decide +kernel
private theorem ragRom3 : LevelRom 69839 3 6 := by decide +kernel
private theorem ragRom4 : LevelRom 69864 4 3 := by decide +kernel
private theorem ragRom5 : LevelRom 69877 5 2 := by decide +kernel
private theorem ragTrans2 : Site 69791 (transOps 2 992) 3 3 := by decide +kernel
private theorem ragTrans3 : Site 69836 (transOps 3 480) 3 3 := by decide +kernel
private theorem ragTrans4 : Site 69861 (transOps 4 224) 3 3 := by decide +kernel
private theorem ragTrans5 : Site 69874 (transOps 5 96) 3 3 := by decide +kernel

private theorem intOff (g h : Nat) :
    (h = 1 → nodeAddress 1 (baseIndex g 1 + 31) = rowAddress 1 (baseIndex g 2) + 1472) ∧
    (h = 2 → nodeAddress 2 (baseIndex g 2 + 15) = rowAddress 2 (baseIndex g 3) + 704) ∧
    (h = 3 → nodeAddress 3 (baseIndex g 3 + 7) = rowAddress 3 (baseIndex g 4) + 320) ∧
    (h = 4 → nodeAddress 4 (baseIndex g 4 + 3) = rowAddress 4 (baseIndex g 5) + 128) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    (simp [nodeAddress, rowAddress, Late.gapOffset, baseIndex, sizeAt, slots, depth, leaves, S4.radix]; omega)

private theorem interiorRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover)
    (k r g : Nat) (bg : g < 174762) (s : MachineState) (pc : s.pc = pcAt 69500)
    (ag : Agree (fastCellRegs k r g 1 0) s) (view : Opener.View o td ps (bank C g 1 0) s) :
    ∃ u, DetRun o image s 218 u 652 62 ∧ u.pc = pcAt 69718 ∧
      Agree (fastCellRegs k r g 5 1) u ∧ Opener.View o td ps (bank C g 6 0) u := by
  obtain ⟨h1o, h2o, h3o, h4o⟩ := intOff g 1
  obtain ⟨a1, r1, p1, ag1, v1⟩ := runLevel o td ps C k r g 1 32 69500 (by decide) (by decide) (by decide) (by decide)
    (by change 32 * g + 31 < 5592406; omega) (fun h => by change 32 < 32 at h; omega) intRom1 s pc ag view
  obtain ⟨ok2, in2⟩ := transFacts k r g 1 31 1472 bg.le (by decide) (by decide) (h1o rfl) (by decide)
  obtain ⟨b2, t2, pb2, mb2, rb2, _⟩ := arithRun o _ 3 3 _ _ a1 p1 ag1 ok2 intTrans2
  obtain ⟨a2, r2, p2, ag2, v2⟩ := runLevel o td ps C k r g 2 16 69597 (by decide) (by decide) (by decide) (by decide)
    (by change 16 * g + 15 < 2796203; omega) (fun h => by change 16 < 16 at h; omega) intRom2 b2 pb2 (Agree.weaken rb2 in2) (v1.same mb2)
  obtain ⟨ok3, in3⟩ := transFacts k r g 2 15 704 bg.le (by decide) (by decide) ((intOff g 2).2.1 rfl) (by decide)
  obtain ⟨b3, t3, pb3, mb3, rb3, _⟩ := arithRun o _ 3 3 _ _ a2 p2 ag2 ok3 intTrans3
  obtain ⟨a3, r3, p3, ag3, v3⟩ := runLevel o td ps C k r g 3 8 69662 (by decide) (by decide) (by decide) (by decide)
    (by change 8 * g + 7 < 1398102; omega) (fun h => by change 8 < 8 at h; omega) intRom3 b3 pb3 (Agree.weaken rb3 in3) (v2.same mb3)
  obtain ⟨ok4, in4⟩ := transFacts k r g 3 7 320 bg.le (by decide) (by decide) ((intOff g 3).2.2.1 rfl) (by decide)
  obtain ⟨b4, t4, pb4, mb4, rb4, _⟩ := arithRun o _ 3 3 _ _ a3 p3 ag3 ok4 intTrans4
  obtain ⟨a4, r4, p4, ag4, v4⟩ := runLevel o td ps C k r g 4 4 69695 (by decide) (by decide) (by decide) (by decide)
    (by change 4 * g + 3 < 699051; omega) (fun h => by change 4 < 4 at h; omega) intRom4 b4 pb4 (Agree.weaken rb4 in4) (v3.same mb4)
  obtain ⟨ok5, in5⟩ := transFacts k r g 4 3 128 bg.le (by decide) (by decide) ((intOff g 4).2.2.2 rfl) (by decide)
  obtain ⟨b5, t5, pb5, mb5, rb5, _⟩ := arithRun o _ 3 3 _ _ a4 p4 ag4 ok5 intTrans5
  obtain ⟨u, r5, pu, agu, vu⟩ := runLevel o td ps C k r g 5 2 69712 (by decide) (by decide) (by decide) (by decide)
    (by change 2 * g + 1 < 349526; omega) (fun h => by change 2 < 2 at h; omega) intRom5 b5 pb5 (Agree.weaken rb5 in5) (v4.same mb5)
  have tot := (((((((r1.trans t2).trans r2).trans t3).trans r3).trans t4).trans r4).trans t5).trans r5
  exact ⟨u, tot, pu, agu, vu⟩

private theorem raggedRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover)
    (k r : Nat) (s : MachineState) (pc : s.pc = pcAt 69727)
    (ag : Agree (fastCellRegs k r 174762 1 0) s) (view : Opener.View o td ps (bank C 174762 1 0) s) :
    ∃ u, DetRun o image s 157 u 465 44 ∧ u.pc = pcAt 69718 ∧
      Agree (fastCellRegs k r 174762 5 1) u ∧ Opener.View o td ps (bank C 174762 6 0) u := by
  obtain ⟨a1, r1, p1, ag1, v1⟩ := runLevel o td ps C k r 174762 1 22 69727 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) ragRom1 s pc ag view
  obtain ⟨ok2, in2⟩ := transFacts k r 174762 1 21 992 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b2, t2, pb2, mb2, rb2, _⟩ := arithRun o _ 3 3 _ _ a1 p1 ag1 ok2 ragTrans2
  obtain ⟨a2, r2, p2, ag2, v2⟩ := runLevel o td ps C k r 174762 2 11 69794 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) ragRom2 b2 pb2 (Agree.weaken rb2 in2) (v1.same mb2)
  obtain ⟨ok3, in3⟩ := transFacts k r 174762 2 10 480 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b3, t3, pb3, mb3, rb3, _⟩ := arithRun o _ 3 3 _ _ a2 p2 ag2 ok3 ragTrans3
  obtain ⟨a3, r3, p3, ag3, v3⟩ := runLevel o td ps C k r 174762 3 6 69839 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) ragRom3 b3 pb3 (Agree.weaken rb3 in3) (v2.same mb3)
  obtain ⟨ok4, in4⟩ := transFacts k r 174762 3 5 224 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b4, t4, pb4, mb4, rb4, _⟩ := arithRun o _ 3 3 _ _ a3 p3 ag3 ok4 ragTrans4
  obtain ⟨a4, r4, p4, ag4, v4⟩ := runLevel o td ps C k r 174762 4 3 69864 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) ragRom4 b4 pb4 (Agree.weaken rb4 in4) (v3.same mb4)
  obtain ⟨ok5, in5⟩ := transFacts k r 174762 4 2 96 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b5, t5, pb5, mb5, rb5, _⟩ := arithRun o _ 3 3 _ _ a4 p4 ag4 ok5 ragTrans5
  obtain ⟨a5, r5, p5, ag5, v5⟩ := runLevel o td ps C k r 174762 5 2 69877 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) ragRom5 b5 pb5 (Agree.weaken rb5 in5) (v4.same mb5)
  have jmp := liftRun o (S4.Machine.jump .opening 69883 69718 a5 p5 (by decide))
  let u := a5.setPC (pcAt 69718)
  have agU : Agree (fastCellRegs k r 174762 5 1) u := fun q x eq => ag5 q x eq
  have tot := ((((((((r1.trans t2).trans r2).trans t3).trans r3).trans t4).trans r4).trans t5).trans r5).trans jmp
  exact ⟨u, tot, rfl, agU, v5.same rfl⟩

def fastBodySteps (g : Nat) := if g = 174762 then 201 else 261
def fastBodyCycles (g : Nat) := if g = 174762 then 518 else 704

private theorem fastBody (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (xs : List Index)
    (r : Nat) (i : Index) (s : MachineState) (pc : s.pc = pcAt 69456)
    (ag : Agree (fastLoaded ps.card r i.val) s) (view : Opener.View o td ps (Opener.seen xs) s) :
    let g := i.val / 96
    ∃ u, DetRun o image s (fastBodySteps g) u (fastBodyCycles g) (per i) ∧ u.pc = pcAt 69718 ∧
      Agree (fastCellRegs ps.card r g 5 1) u ∧ Opener.View o td ps (Opener.seen (xs ++ [i])) u := by
  intro g
  let C := Opener.copied (Opener.seen xs) i
  have bi : i.val < 16777216 := i.isLt
  have bg : g ≤ 174762 := by dsimp [g]; omega
  obtain ⟨a, copy, pa, ra, va⟩ := fastCopyHead o td ps i _ r s pc ag view
  obtain ⟨ok1, f1⟩ := fastOneHeadFacts ps.card r i.val bi
  obtain ⟨b, head, pb, mb, rb, _⟩ := arithRun o _ _ _ _ _ a pa ra ok1 fastOneHeadSite
  have agB := Agree.weaken rb f1
  have vB : Opener.View o td ps (bank C g 1 0) b := (va.same mb).equiv (fun _ _ => before)
  have br := branchLT o b 69498 69727 g 174762 .x6 .x4 pb
    (by decide) (by decide) (by decide) (agB .x6 g rfl) (agB .x4 174762 rfl) (by omega) (by decide)
  by_cases lt : g < 174762
  · have ng : g ≠ 174762 := by omega
    simp only [if_pos lt] at br
    let c := b.setPC (pcAt 69500)
    have agC : Agree (fastCellRegs ps.card r g 1 0) c := fun q x eq => agB q x eq
    obtain ⟨u, levels, pu, agu, vu⟩ := interiorRun o td ps C ps.card r g lt c rfl agC (vB.same rfl)
    have pEq : per i = 62 := by unfold per; dsimp [g] at lt; split_ifs <;> omega
    simp only [fastBodySteps, fastBodyCycles, if_neg ng, pEq]
    exact ⟨u, ((copy.trans head).trans br).trans levels, pu, agu, vu.equiv (allDone xs i)⟩
  · have eqg : g = 174762 := by omega
    simp only [if_neg lt] at br
    let c := b.setPC (pcAt 69727)
    have agC : Agree (fastCellRegs ps.card r 174762 1 0) c := by rw [← eqg]; exact fun q x eq => agB q x eq
    have vC : Opener.View o td ps (bank C 174762 1 0) c := by rw [← eqg]; exact vB.same rfl
    obtain ⟨u, levels, pu, agu, vu⟩ := raggedRun o td ps C ps.card r c rfl agC vC
    have pEq : per i = 44 := by unfold per; dsimp [g] at eqg; split_ifs <;> omega
    have vu' : Opener.View o td ps (bank C g 6 0) u := by rw [eqg]; exact vu
    have agu' : Agree (fastCellRegs ps.card r g 5 1) u := by rw [eqg]; exact agu
    simp only [fastBodySteps, fastBodyCycles, if_pos eqg, pEq]
    exact ⟨u, ((copy.trans head).trans br).trans levels, pu, agu', vu'.equiv (allDone xs i)⟩

def fastEdgePC (k r : Nat) := if r = k then 69720 else 69455

private theorem fastNextOK (k r g : Nat) (br : r < k) :
    let v := fastCellRegs k r g 5 1
    okList v updateOps ∧ Includes (fastBaseRegs k (r + 1)) (finalRegs v updateOps) := by
  constructor
  · simp [updateOps, fastCellRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
  · intro reg n e; cases reg <;>
      simp_all [updateOps, fastCellRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] <;> omega

private theorem fastIteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br : r < ps.card)
    (s : MachineState) (pc : s.pc = pcAt 69455) (ag : Agree (fastBaseRegs ps.card r) s)
    (mem : Opener.View o td ps (Opener.seen ((indices ps).take r)) s) :
    let i := S4.recordIndex ps r
    ∃ t, DetRun o image s (1 + fastBodySteps (i.val / 96) + 1 + 1) t (1 + fastBodyCycles (i.val / 96) + 1 + 1) (per i) ∧
      t.pc = pcAt (fastEdgePC ps.card (r + 1)) ∧ Agree (fastBaseRegs ps.card (r + 1)) t ∧
      Opener.View o td ps (Opener.seen ((indices ps).take (r + 1))) t := by
  intro i
  obtain ⟨first, ip, same, loaded⟩ := fastIndexLoad o td ps r br s _ mem ag pc
  obtain ⟨v, body, atEnd, state, updated⟩ := fastBody o td ps ((indices ps).take r) r i _ ip loaded (mem.same same)
  obtain ⟨ok, forms⟩ := fastNextOK ps.card r (i.val / 96) br
  obtain ⟨w, inc, edge, nm, post, _⟩ := arithRun o 69718 1 1 updateOps _ v atEnd state ok
    (by decide +kernel : Site 69718 updateOps 1 1)
  have ready := Agree.weaken post forms
  have ctrl := S4.Machine.branch .opening 69719 69455 .x9 .x18 false (by decide) w edge
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have cur := ready .x9 (indexBase + 8 * (r + 1)) rfl
  have fin := ready .x18 (ps.card * 2^3 + indexBase) rfl
  rw [show ps.card * 2^3 + indexBase = indexBase + 8 * ps.card by rw [show (2 : Nat)^3 = 8 from rfl]; omega] at fin
  have cmp : ((w.getReg .x9 == w.getReg .x18) == false) = decide (r + 1 ≠ ps.card) := by
    rw [cur, fin, S4.Machine.eqNatural _ _ (by unfold indexBase; omega) (by unfold indexBase; omega)]
    by_cases last : r + 1 = ps.card
    · rw [decide_eq_true (show indexBase + 8 * (r + 1) = indexBase + 8 * ps.card by omega)]; simp [last]
    · rw [decide_eq_false (show ¬indexBase + 8 * (r + 1) = indexBase + 8 * ps.card by omega)]; simp [last]
  rw [cmp] at ctrl
  let z := w.setPC (pcAt (fastEdgePC ps.card (r + 1)))
  have last : DetRun o image w 1 z 1 0 := by
    apply liftRun
    by_cases e : r + 1 = ps.card <;> simp [z, fastEdgePC, e] at ctrl ⊢ <;> exact ctrl
  have hr : r < (indices ps).length := by simpa [indices] using br
  have xs : ((indices ps).take r) ++ [i] = (indices ps).take (r + 1) := by
    rw [List.take_succ_eq_append_getElem hr]; change _ ++ [(indices ps)[r]?.getD _] = _
    rw [List.getElem?_eq_getElem hr]; rfl
  rw [xs] at updated
  refine ⟨z, ?_, rfl, ready, updated.same nm⟩
  have all := ((first.trans body).trans inc).trans last
  simpa only [Nat.zero_add, Nat.add_zero] using all

def cleanupOps : List Op := [.pos .x1 .x0 0, .pos .x3 .x0 0, .pos .x4 .x0 0, .pos .x26 .x0 0, .pos .x30 .x0 0, .pos .x31 .x0 0]
theorem cleanupSite : Site 69720 cleanupOps 6 6 := by decide +kernel
theorem cleanupFacts (k : Nat) :
    okList (fastBaseRegs k k) cleanupOps ∧ Includes (finishRegs k) (finalRegs (fastBaseRegs k k) cleanupOps) := by
  constructor
  · simp [cleanupOps, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
  · intro reg n e; cases reg <;>
      simp_all [cleanupOps, finishRegs, zeroRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number]

private def fastBatchCount (xs : List Index) := (xs.map per).sum
private theorem fastCountBatch (ps : Positions) : fastBatchCount (indices ps) = RungD.publicCalls 6 ps := by
  have eqv : (↑(indices ps) : Multiset Index) = ps.val := Finset.sort_eq _ _
  have eq : RungD.publicCalls 6 ps = ps.sum per := by
    apply Finset.sum_congr rfl; intro i _; exact calls96 i
  rw [eq]; change _ = (ps.val.map per).sum; rw [← eqv]; rfl

theorem fastLoopRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (non : 0 < ps.card) (s : MachineState)
    (pc : s.pc = pcAt 37356) (ag : Agree (finalRegs (abi ps.card) initOps) s)
    (mem : Opener.View o td ps (Opener.seen []) s) :
    ∃ t n c, DetRun o image s n t c (RungD.publicCalls 6 ps) ∧
      n ≤ 264 * ps.card + 36 ∧ c ≤ 707 * ps.card + 36 ∧
      t.pc = pcAt 37951 ∧ Agree (finishRegs ps.card) t ∧ Opener.View o td ps (Opener.seen (indices ps)) t := by
  have j0 := liftRun o (S4.Machine.jump .opening 37356 69427 s pc (by decide))
  let s0 := s.setPC (pcAt 69427)
  have ag0 : Agree (finalRegs (abi ps.card) initOps) s0 := fun q x eq => ag q x eq
  obtain ⟨okI, fI⟩ := fastInitOK ps.card
  obtain ⟨a, init, pa, ma, ra, _⟩ := arithRun o 69427 28 28 fastInitOps _ s0 rfl ag0 okI fastInitSite
  let k := ps.card; let xs := indices ps
  have ind (r : Nat) (br : r ≤ k) : ∃ t n c, DetRun o image a n t c (fastBatchCount (xs.take r)) ∧
      n ≤ 264 * r ∧ c ≤ 707 * r ∧ t.pc = pcAt (fastEdgePC k r) ∧ Agree (fastBaseRegs k r) t ∧
      Opener.View o td ps (Opener.seen (xs.take r)) t := by
    induction r with
    | zero =>
      refine ⟨a, 0, 0, DetRun.refl o image a, by decide, by decide, ?_, Agree.weaken ra fI, mem.same ma⟩
      simpa only [fastEdgePC, k, if_neg (by omega : ¬0 = ps.card)] using pa
    | succ r ih =>
      obtain ⟨u, n, c, pre, ns, cs, ip, regs, known⟩ := ih (by omega)
      have lt : r < k := by omega
      rw [fastEdgePC, if_neg (by omega : r ≠ k)] at ip
      obtain ⟨t, step, out, ready, view⟩ := fastIteration o td ps r lt u ip regs known
      let i := S4.recordIndex ps r
      have hx : r < xs.length := by simpa only [xs, indices, Finset.length_sort] using lt
      have pick : xs[r] = i := (show (xs[r]?).getD ⟨0, by decide⟩ = xs[r] by rw [List.getElem?_eq_getElem hx]; rfl).symm
      have nextCount : fastBatchCount (xs.take (r + 1)) = fastBatchCount (xs.take r) + per i := by
        rw [List.take_succ_eq_append_getElem hx, pick]; simp [fastBatchCount]
      rw [nextCount]
      refine ⟨_, _, _, pre.trans step, ?_, ?_, out, ready, view⟩
      · have bs : fastBodySteps (i.val / 96) ≤ 261 := by unfold fastBodySteps; split <;> decide
        change n + (1 + fastBodySteps (i.val / 96) + 1 + 1) ≤ 264 * (r + 1); omega
      · have bc : fastBodyCycles (i.val / 96) ≤ 704 := by unfold fastBodyCycles; split <;> decide
        change c + (1 + fastBodyCycles (i.val / 96) + 1 + 1) ≤ 707 * (r + 1); omega
  obtain ⟨w, n, c, whole, ns, cs, atEnd, ready, known⟩ := ind k le_rfl
  have len : xs.length = k := Finset.length_sort ..
  rw [List.take_of_length_le len.le, fastCountBatch] at whole
  rw [List.take_of_length_le len.le] at known
  have pcCl : w.pc = pcAt 69720 := by simpa [fastEdgePC] using atEnd
  obtain ⟨okC, fC⟩ := cleanupFacts k
  obtain ⟨z, cl, pz, mz, rz, _⟩ := arithRun o 69720 6 6 cleanupOps _ w pcCl ready okC cleanupSite
  have jEnd := liftRun o (S4.Machine.jump .opening 69726 37951 z pz (by decide))
  let t := z.setPC (pcAt 37951)
  have agT : Agree (finishRegs k) t := fun q x eq => (Agree.weaken rz fC) q x eq
  have fullRun := (((j0.trans init).trans whole).trans cl).trans jEnd
  refine ⟨t, 1 + 28 + n + 6 + 1, 1 + 28 + c + 6 + 1, ?_, by omega, by omega, rfl, agT, known.same mz⟩
  simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using fullRun

end CommitGolfCandidate.RungD.Opener
