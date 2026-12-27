import CommitGolfCandidate.RungAProgram
import CommitGolfCandidate.RungABoundaryFacts
import CommitGolfCandidate.RDOpenCopy
import CommitGolfCandidate.RDOpenCover
import CommitGolfCandidate.RDOpenHash
import CommitGolfCandidate.RungACells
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
  | .x2 => some 68719450080
  | .x3 => some 3
  | .x4 => some 349525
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
  | .x27 => some 155648
  | .x28 => some 4416
  | .x31 => some (tdAddress + Late.levelOffset 1)
  | _ => none

def fastLoaded (k r i : Nat) : NRegs := fun q => if q = .x19 then some i else fastBaseRegs k r q
/-- Registers of the ordinary-mode leaf copy loop (x3 holds the divisor 3 there). -/
def ordRegs (k r : Nat) : NRegs := fun q => if q = .x3 then some 3 else if q = .x30 then some 276 else fastBaseRegs k r q
def ordLoaded (k r i : Nat) : NRegs := fun q => if q = .x19 then some i else ordRegs k r q
def fastPreRegs (k r i : Nat) : NRegs := fun q => match q with
  | .x22 => some (i / 3) | .x7 => some (276 * (i / 3)) | _ => ordLoaded k r i q
def fastParRegs (k r i : Nat) : NRegs := fun q => if q = .x6 then some (60 * (i / 3 % 2)) else fastPreRegs k r i q
def fastCopyRegs (k r i : Nat) : NRegs := fun q => match q with
  | .x22 => some (i / 3) | .x20 => some (triple (i / 3) - 120) | .x21 => some (tdAddress + 96 * (i / 3))
  | _ => ordRegs k r q
def fastAfterCopy (k r i : Nat) : NRegs := fun q => if q = .x22 then some (i / 3) else ordRegs k r q

def levelShift : Nat → Nat | 1 => 768 | 2 => 384 | 3 => 192 | 4 => 96 | _ => 48
def fastCellRegs (k r g h n : Nat) : NRegs := fun q => match q with
  | .x6 => some g
  | .x19 => some (levelShift h * g)
  | .x10 => some (Opener.source h (halfBase g h + n))
  | .x12 => some (nodeAddress h (halfBase g h + n))
  | _ => fastBaseRegs k r q

def fastInitOps : List Op := [
  .pos .x11 .x0 96,
  .pos .x13 .x0 0,
  .hi .x24 393216,
  .add .x24 .x8 .x24,
  .pos .x26 .x24 120,
  .pos .x3 .x0 3,
  -- The opening ABI already supplies 4096 in x10.
  .pos .x28 .x10 320,
  .hi .x4 85,
  .pos .x4 .x4 1365,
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
  .hi .x27 38]

theorem fastInitSite : Site 64766 fastInitOps 22 22 := by decide +kernel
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
    (pc : s.pc = pcAt 64788) :
    let i := S4.recordIndex ps r
    let t := alu s .x19 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc = pcAt 64789 ∧ t.mem = s.mem ∧ Agree (fastLoaded ps.card r i.val) t := by
  intro i t
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have ptr := ag .x9 (indexBase + 8 * r) rfl
  have ld := R4b.justLoad s .x19 .x9 0 (indexBase + 8 * r) (by rw [ptr]; exact BitVec.add_zero _)
    ⟨by unfold indexBase; change _ ≤ 68719476736; omega, by unfold indexBase; omega⟩
  rw [mem.index r br] at ld
  have got := ld.exec 64788 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 64788 [.LD .x19 .x9 0]))
  refine ⟨liftRun o got.1, got.2, rfl, ?_⟩
  intro reg n h; unfold fastLoaded at h; split at h
  next eq => subst reg; cases h; exact aluGet _ _ _ (by decide)
  next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)

private theorem ordIndexLoad (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br : r < ps.card)
    (s : MachineState) (C : Cover) (mem : Opener.View o td ps C s) (ag : Agree (ordRegs ps.card r) s)
    (pc : s.pc = pcAt 69628) :
    let i := S4.recordIndex ps r
    let t := alu s .x19 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc = pcAt 69629 ∧ t.mem = s.mem ∧ Agree (ordLoaded ps.card r i.val) t := by
  intro i t
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have ptr := ag .x9 (indexBase + 8 * r) rfl
  have ld := R4b.justLoad s .x19 .x9 0 (indexBase + 8 * r) (by rw [ptr]; exact BitVec.add_zero _)
    ⟨by unfold indexBase; change _ ≤ 68719476736; omega, by unfold indexBase; omega⟩
  rw [mem.index r br] at ld
  have got := ld.exec 69628 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 69628 [.LD .x19 .x9 0]))
  refine ⟨liftRun o got.1, got.2, rfl, ?_⟩
  intro reg n h; unfold ordLoaded at h; split at h
  next eq => subst reg; cases h; exact aluGet _ _ _ (by decide)
  next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)

def fastCopyPre : List Op := [.div .x22 .x19 .x3, .mul .x7 .x22 .x30]
theorem fastCopyPreSite : Site 69629 fastCopyPre 2 8 := by decide +kernel
theorem fastCopyPreFacts (k r i : Nat) (bi : i < 16777216) :
    okList (ordLoaded k r i) fastCopyPre ∧ Includes (fastPreRegs k r i) (finalRegs (ordLoaded k r i) fastCopyPre) := by
  constructor
  · simp [fastCopyPre, ordLoaded, ordRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number] <;> omega
  · intro q v e; cases q <;> simp [fastCopyPre, fastPreRegs, ordLoaded, ordRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at e ⊢ <;> omega

private theorem mask1 (n : Nat) : (W n &&& 1#64) = W (n % 2) := by
  change (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2^1 - 1)) = _
  rw [← BitVec.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask60 (n : Nat) : ((0#64 - W (n % 2)) &&& signExtend12 60) = W (60 * (n % 2)) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with e | e <;> rw [e] <;> decide

private theorem parity60 (o : Oracle) (s : MachineState) (k r i : Nat)
    (pc : s.pc = pcAt 69631) (a : Agree (fastPreRegs k r i) s) :
    ∃ t, DetRun o image s 3 t 3 0 ∧ t.pc = pcAt 69634 ∧ t.mem = s.mem ∧ Agree (fastParRegs k r i) t := by
  let s1 := alu s .x6 (W (i / 3 % 2))
  have r1 : DetRun o image s 1 s1 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening 69631 (by decide) s pc).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening 69631 (.ANDI .x6 .x22 1))))
    change some (alu s .x6 (s.getReg .x22 &&& 1#64)) = some s1
    rw [a .x22 _ rfl, mask1]
  have pc1 : s1.pc = pcAt (69631 + 1) := (congrArg (· + 4) pc).trans (Late.pc_succ _).symm
  let s2 := alu s1 .x6 (0#64 - W (i / 3 % 2))
  have r2 : DetRun o image s1 1 s2 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (69631 + 1) (by decide) s1 pc1).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening (69631 + 1) (.SUB .x6 .x0 .x6))))
    change some (alu s1 .x6 (s1.getReg .x0 - s1.getReg .x6)) = some s2
    have z0 : s1.getReg .x0 = 0#64 := rfl
    have z6 : s1.getReg .x6 = W (i / 3 % 2) := aluGet _ _ _ (by decide)
    rw [z0, z6]
  have pc2 : s2.pc = pcAt (69631 + 2) := (congrArg (· + 4) pc1).trans (Late.pc_succ _).symm
  let s3 := alu s2 .x6 (W (60 * (i / 3 % 2)))
  have r3 : DetRun o image s2 1 s3 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (69631 + 2) (by decide) s2 pc2).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening (69631 + 2) (.ANDI .x6 .x6 60))))
    change some (alu s2 .x6 (s2.getReg .x6 &&& signExtend12 60)) = some s3
    have z6 : s2.getReg .x6 = 0#64 - W (i / 3 % 2) := aluGet _ _ _ (by decide)
    rw [z6, mask60]
  have pc3 : s3.pc = pcAt 69634 := (congrArg (· + 4) pc2).trans (Late.pc_succ _).symm
  refine ⟨s3, (r1.trans r2).trans r3, pc3, rfl, ?_⟩
  intro q v h; unfold fastParRegs at h; split at h
  next eq => subst q; cases h; exact aluGet _ _ _ (by decide)
  next ne =>
    have k3 := aluKeep s2 .x6 (W (60 * (i / 3 % 2))) q (Ne.symm ne)
    have k2 := aluKeep s1 .x6 (0#64 - W (i / 3 % 2)) q (Ne.symm ne)
    have k1 := aluKeep s .x6 (W (i / 3 % 2)) q (Ne.symm ne)
    exact (k3.trans (k2.trans k1)).trans (a _ _ h)

def fastCopyPost : List Op := [.sub .x7 .x7 .x6, .add .x20 .x24 .x7, .shl .x6 .x22 5, .shl .x7 .x22 6, .add .x7 .x6 .x7, .add .x21 .x8 .x7]
theorem fastCopyPostSite : Site 69634 fastCopyPost 6 6 := by decide +kernel
theorem fastCopyPostFacts (k r i : Nat) (bi : i < 16777216) :
    okList (fastParRegs k r i) fastCopyPost ∧ Includes (fastCopyRegs k r i) (finalRegs (fastParRegs k r i) fastCopyPost) := by
  constructor
  · simp [fastCopyPost, fastParRegs, fastPreRegs, ordLoaded, ordRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro q v e; cases q <;>
      simp [fastCopyPost, fastCopyRegs, fastParRegs, fastPreRegs, ordLoaded, ordRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, triple, rowBase, tdAddress] at e ⊢ <;> omega

private theorem fastCopyRom : ∀ j : Fin 12,
    S4.Machine.stands .opening (69640 + 2 * j.val) (copyLoad j) ∧
    S4.Machine.stands .opening (69640 + 2 * j.val + 1) (copyStore j) ∧
    signExtend12 (BitVec.ofNat 12 (120 + 8 * j.val)) = W (120 + 8 * j.val) ∧
    signExtend12 (BitVec.ofNat 12 (8 * j.val)) = W (8 * j.val) := by decide +kernel

private theorem fastWordRun (s : MachineState) (j : Fin 12) (src dst : Nat)
    (ip : s.pc = pcAt (69640 + 2 * j.val)) (rp : s.getReg .x20 = W src) (wp : s.getReg .x21 = W dst)
    (sr : Safe (src + 120 + 8 * j.val) 8) (dr : Safe (dst + 8 * j.val) 8) :
    ∃ u, Runs .opening s u 2 2 ∧ u.pc = pcAt (69640 + 2 * (j.val + 1)) ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧
      Moved s u (src + 120 + 8 * j.val) (dst + 8 * j.val) 8 := by
  obtain ⟨enc1, enc2, ia, ib⟩ := fastCopyRom j
  let t := execInstrBr s (copyLoad j)
  let u := execInstrBr t (copyStore j)
  have a : s.getReg .x20 + signExtend12 (BitVec.ofNat 12 (120 + 8 * j.val)) = W (src + 120 + 8 * j.val) := by
    rw [rp, ia, ← BitVec.ofNat_add, Nat.add_assoc]
  have b : t.getReg .x21 + signExtend12 (BitVec.ofNat 12 (8 * j.val)) = W (dst + 8 * j.val) := by
    change s.getReg .x21 + _ = _; rw [wp, ib, ← BitVec.ofNat_add]
  have first : Runs .opening s t 1 1 := by
    apply S4.Machine.one (by change 69640 + 2 * j.val < 69884; have := j.isLt; omega) ip _ (S4.Machine.stood enc1)
    have safe : memoryArgumentsValid s (copyLoad j) = true := by change accessValid _ 8 = true; rw [a]; exact sr.valid
    change (if memoryArgumentsValid s _ then some t else none) = some t; rw [if_pos safe]
  have pc1 : t.pc = pcAt (69640 + 2 * j.val + 1) := (congrArg (· + 4) ip).trans (Late.pc_succ _).symm
  have last : Runs .opening t u 1 1 := by
    apply S4.Machine.one (by change 69640 + 2 * j.val + 1 < 69884; have := j.isLt; omega) pc1 _ (S4.Machine.stood enc2)
    have safe : memoryArgumentsValid t (copyStore j) = true := by change accessValid _ 8 = true; rw [b]; exact dr.valid
    change (if memoryArgumentsValid t _ then some u else none) = some u; rw [if_pos safe]
  have data : t.getReg .x29 = s.getMem (W (src + 120 + 8 * j.val)) := by
    change (s.setReg .x29 (s.getMem _)).getReg .x29 = _
    rw [MachineState.getReg_setReg_eq (by decide : Reg.x29 ≠ .x0), a]
  have mem : u.mem = (copyDword s (src + 120 + 8 * j.val) (dst + 8 * j.val)).mem := by
    change (t.setMem (t.getReg .x21 + _) (t.getReg .x29)).mem = _; rw [data, b]; rfl
  have inc : u.pc = pcAt (69640 + 2 * j.val + 1 + 1) := (congrArg (· + 4) pc1).trans (Late.pc_succ _).symm
  refine ⟨u, first.trans last, inc.trans (congrArg pcAt (by omega)), ?_,
    (S4.Machine.movedDword s _ _ (dr.1.trans (by decide)) sr.2 dr.2).congr rfl mem⟩
  intro q ne; dsimp only [u, t, copyStore, copyLoad, execInstrBr, MachineState.getReg_setPC]
  cases q <;> first | rfl | contradiction

private theorem fastCopyRun (o : Oracle) (s : MachineState) (i : Index)
    (pc : s.pc = pcAt 69640) (src : s.getReg .x20 = W (triple (i.val / 3) - 120))
    (dst : s.getReg .x21 = W (tdAddress + 96 * (i.val / 3))) :
    ∃ u, DetRun o image s 24 u 24 0 ∧ u.pc = pcAt 69664 ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧
      Moved s u (triple (i.val / 3)) (tdAddress + 96 * (i.val / 3)) 96 := by
  let a := triple (i.val / 3)
  let b := tdAddress + 96 * (i.val / 3)
  have bound : i.val < 16777216 := i.isLt
  have ra : 5905584160 ≤ a ∧ a + 96 ≤ 7650410528 ∧ a % 8 = 0 := by dsimp [a, triple, rowBase]; omega
  have rb : 4294971424 ≤ b ∧ b + 96 ≤ 4831842400 ∧ b % 8 = 0 := by dsimp [b, tdAddress]; omega
  have eq : a - 120 + 120 = a := by omega
  have chain (k : Nat) (bk : k ≤ 12) : ∃ u, Runs .opening s u (2 * k) (2 * k) ∧
      u.pc = pcAt (69640 + 2 * k) ∧ (∀ q, q ≠ .x29 → u.getReg q = s.getReg q) ∧ Moved s u a b (8 * k) := by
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
    (s : MachineState) (pc : s.pc = pcAt 69629) (ag : Agree (ordLoaded ps.card r i.val) s)
    (v : Opener.View o td ps C s) :
    ∃ u, DetRun o image s 35 u 41 0 ∧ u.pc = pcAt 69664 ∧ Agree (fastAfterCopy ps.card r i.val) u ∧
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

def fastOneHead : List Op := [.div .x29 .x19 .x3, .shr .x6 .x29 4, .shl .x7 .x6 8, .shl .x19 .x6 9, .add .x19 .x19 .x7, .add .x12 .x31 .x19, .mul .x7 .x6 .x28, .add .x10 .x26 .x7]
theorem fastOneHeadSite : Site 64789 fastOneHead 8 14 := by decide +kernel
theorem fastOneHeadFacts (k r i : Nat) (bi : i < 16777216) :
    okList (fastLoaded k r i) fastOneHead ∧
    Includes (fastCellRegs k r (i / 48) 1 0) (finalRegs (fastLoaded k r i) fastOneHead) := by
  constructor
  · simp [fastOneHead, fastLoaded, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro q v e; cases q <;>
      simp [fastOneHead, fastCellRegs, levelShift, Opener.source, halfBase, halfSize,
        fastLoaded, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, triple, rowBase, tdAddress, nodeAddress, Late.gapOffset, S4.radix] at e ⊢ <;> omega

def stepOps (h n : Nat) : List Op :=
  [.pos .x10 .x10 (if h = 1 then (if n % 2 = 0 then 216 else 336) else 96),
   .pos .x12 .x12 (if n % 2 = 0 then 32 else 64)]

private theorem stepFacts (k r g h n : Nat) (bh1 : 1 ≤ h) (bh5 : h ≤ 4) :
    okList (fastCellRegs k r g h n) (stepOps h n) ∧
    Includes (fastCellRegs k r g h (n + 1)) (finalRegs (fastCellRegs k r g h n) (stepOps h n)) := by
  interval_cases h
  all_goals
    constructor
    · simp [stepOps, fastCellRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number]; split_ifs <;> omega
    · intro q v e; cases q <;>
        simp [stepOps, fastCellRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number,
          Opener.source, halfBase, halfSize, triple, rowAddress, nodeAddress, Late.gapOffset, S4.radix] at e ⊢ <;> (try split_ifs at *) <;> omega

def baseRegH : Nat → Reg | 2 => .x1 | 3 => .x23 | 4 => .x25 | _ => .x27
def transOps (hNext negOff : Nat) : List Op :=
  [.neg .x10 .x12 negOff, .shr .x19 .x19 1, .add .x12 (baseRegH hNext) .x19]

private theorem transFacts (k r g h lastN negOff : Nat) (bg : g ≤ 349525) (bh1 : 1 ≤ h) (bh4 : h ≤ 3)
    (hoff : nodeAddress h (halfBase g h + lastN) = rowAddress h (halfBase g (h + 1)) + negOff)
    (hneg : 0 < negOff ∧ negOff ≤ 2048) :
    okList (fastCellRegs k r g h lastN) (transOps (h + 1) negOff) ∧
    Includes (fastCellRegs k r g (h + 1) 0) (finalRegs (fastCellRegs k r g h lastN) (transOps (h + 1) negOff)) := by
  have hx10 : nodeAddress h (halfBase g h + lastN) - negOff = rowAddress h (halfBase g (h + 1)) := by omega
  interval_cases h
  all_goals
    constructor
    · simp [transOps, baseRegH, fastCellRegs, levelShift, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
      refine ⟨⟨hneg.1, hneg.2, ?_⟩, by omega⟩
      rw [hoff]; omega
    · intro q v e; cases q <;>
        simp [transOps, baseRegH, fastCellRegs, levelShift, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number,
          Opener.source, hx10] at e ⊢ <;>
        first | exact e | ((try simp [tdAddress, nodeAddress, Late.gapOffset, halfBase, halfSize, S4.radix] at e ⊢); omega)

private theorem closeBank (C : Cover) (i : Index) (g h m : Nat) (hm : m ≤ halfSize h)
    (done_ : m < halfSize h → levelCount h ≤ halfBase g h + m) :
    ∀ u v, bank C i g h m u v ↔ bank C i g (h + 1) 0 u v := by
  have pad (d : Nat) (hd : m + d ≤ halfSize h) : ∀ u v, bank C i g h m u v ↔ bank C i g h (m + d) u v := by
    induction d with
    | zero => intro u v; rfl
    | succ d ih =>
      intro u v
      exact (ih (by omega) u v).trans (skipped (by have := done_ (by omega); omega) u v)
  intro u v
  have full := pad (halfSize h - m) (by omega) u v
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

private theorem runLevel (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (i : Index)
    (k r g h m p0 : Nat) (bh1 : 1 ≤ h) (bh5 : h ≤ 4) (hmpos : 0 < m) (hm : m ≤ halfSize h)
    (hreal : halfBase g h + (m - 1) < levelCount h)
    (hdone : m < halfSize h → levelCount h ≤ halfBase g h + m)
    (allKeep : ∀ n, needed i h (halfBase g h+n)) (rom : LevelRom p0 h m)
    (s : MachineState) (pc : s.pc = pcAt p0) (ag : Agree (fastCellRegs k r g h 0) s)
    (view : Opener.View o td ps (bank C i g h 0) s) :
    let st := cellStride h * (m - 1) + lastLen h
    let cy := cellCyc h * (m - 1) + lastCyc h
    ∃ u, DetRun o image s st u cy m ∧ u.pc = pcAt (p0 + st) ∧
      Agree (fastCellRegs k r g h (m - 1)) u ∧ Opener.View o td ps (bank C i g (h + 1) 0) u := by
  intro st cy
  have hlen : hashLength h = lastLen h := by interval_cases h <;> rfl
  have hcyc : hashCycles h = lastCyc h := by interval_cases h <;> rfl
  have hstr : lastLen h + 2 = cellStride h := by interval_cases h <;> rfl
  have hcc : lastCyc h + 2 = cellCyc h := by interval_cases h <;> rfl
  have loop (j : Nat) (hj : j ≤ m - 1) :
      ∃ u, DetRun o image s (cellStride h * j) u (cellCyc h * j) j ∧
        u.pc = pcAt (p0 + cellStride h * j) ∧ Agree (fastCellRegs k r g h j) u ∧
        Opener.View o td ps (bank C i g h j) u := by
    induction j with
    | zero =>
      simpa only [Nat.mul_zero, Nat.add_zero] using ⟨s, DetRun.refl o image s, pc, ag, view⟩
    | succ j ih =>
      have jlt : j < m - 1 := by omega
      obtain ⟨a, pre, pa, ra, va⟩ := ih jlt.le
      obtain ⟨hs, ss⟩ := rom.1 ⟨j, jlt⟩
      obtain ⟨b, call, pb, rb, vb⟩ := Opener.hash g h j (p0 + cellStride h * j) (by omega) (by omega)
        (by omega) (by omega) (allKeep j) va pa hs (ra .x5 0 rfl) (ra .x11 96 rfl) (ra .x13 0 rfl) (ra .x10 _ rfl) (ra .x12 _ rfl)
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
    (by omega) hreal (allKeep (m-1)) va pa rom.2 (ra .x5 0 rfl) (ra .x11 96 rfl) (ra .x13 0 rfl) (ra .x10 _ rfl) (ra .x12 _ rfl)
  rw [hlen, hcyc] at last; rw [hlen] at pu
  have agU : Agree (fastCellRegs k r g h (m - 1)) u := fun q x eq => (ru q).trans (ra _ _ eq)
  have finRun := pre.trans last
  have m1 : m - 1 + 1 = m := by omega
  rw [m1] at vu
  refine ⟨u, ?_, pu.trans (congrArg pcAt (by dsimp [st]; omega)), agU, vu.equiv (closeBank C i g h m hm hdone)⟩
  simpa only [st, cy, m1] using finRun

/-- Sixteen triple-specific prefixes share eight binary continuations. -/
def lanePC (b : Nat) := 38000 + 64*b
def suffixPC (b : Nat) := 64256 + 64*b
def live (hole j : Nat) := if j ≤ hole then j else j-1

def CutRom (p h m hole : Nat) : Prop := ∀ j : Fin m,
    (j.val ≠ hole → hashSite (p + (2*j.val + hashLength h*live hole j.val)) h) ∧
    (j.val+1 < m → Site (p + (2*j.val + hashLength h*live hole (j.val+1))) (stepOps h j.val) 2 2)
instance (p h m hole) : Decidable (CutRom p h m hole) := inferInstanceAs (Decidable (∀ _ : Fin m, _ ∧ _))

private theorem cutLevel (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (i : Index)
    (k r g h m hole p : Nat) (bh : 1 ≤ h) (top : h ≤ 4) (size : m = halfSize h)
    (skip : hole < m) (real : halfBase g h + (m-1) < levelCount h)
    (which : ∀ n, needed i h (halfBase g h+n) ↔ n ≠ hole) (rom : CutRom p h m hole)
    (s : MachineState) (pc : s.pc = pcAt p) (ag : Agree (fastCellRegs k r g h 0) s)
    (view : Opener.View o td ps (bank C i g h 0) s) :
    ∃ u, DetRun o image s ((2+hashLength h)*(m-1)) u ((2+hashCycles h)*(m-1)) (m-1) ∧ u.pc = pcAt (p+(2+hashLength h)*(m-1)) ∧
      Agree (fastCellRegs k r g h (m-1)) u ∧ Opener.View o td ps (bank C i g (h+1) 0) u := by
  have loop (j : Nat) (hj : j ≤ m) :
      ∃ u, DetRun o image s (2*min j (m-1)+hashLength h*live hole j) u (2*min j (m-1)+hashCycles h*live hole j) (live hole j) ∧
        u.pc = pcAt (p+(2*min j (m-1)+hashLength h*live hole j)) ∧ Agree (fastCellRegs k r g h (min j (m-1))) u ∧
        Opener.View o td ps (bank C i g h j) u := by
    induction j with
    | zero => simpa [live] using ⟨s, DetRun.refl o image s, pc, ag, view⟩
    | succ j ih =>
      obtain ⟨a, pre, pa, ra, va⟩ := ih (by omega)
      rw [Nat.min_eq_left (by omega : j ≤ m-1)] at pre pa ra
      obtain ⟨hashRom, stepRom⟩ := rom ⟨j, hj⟩
      have bj : j < halfSize h := by omega
      have bound : halfBase g h+j < levelCount h := by omega
      have cell : ∃ b, DetRun o image s (2*j+hashLength h*live hole (j+1)) b (2*j+hashCycles h*live hole (j+1)) (live hole (j+1)) ∧
          b.pc = pcAt (p+(2*j+hashLength h*live hole (j+1))) ∧ Agree (fastCellRegs k r g h j) b ∧
          Opener.View o td ps (bank C i g h (j+1)) b := by
        by_cases eq : j = hole
        · rw [show live hole (j+1) = live hole j by unfold live;split_ifs <;> omega]
          exact ⟨a, pre, pa, ra, va.equiv (omitted (by omega) bj bound (mt (which j).mp (not_not.mpr eq)))⟩
        · obtain ⟨b, call, pb, rb, vb⟩ := Opener.hash g h j _ (by omega) (by omega) bj bound ((which j).mpr eq) va pa
            (hashRom eq) (ra .x5 0 rfl) (ra .x11 96 rfl) (ra .x13 0 rfl) (ra .x10 _ rfl) (ra .x12 _ rfl)
          rw [show live hole (j+1) = live hole j + 1 by unfold live;split_ifs <;> omega]
          refine ⟨b, ?_, ?_, fun q x e => (rb q).trans (ra _ _ e), vb⟩
          · simpa only [Nat.mul_succ, Nat.add_assoc, Nat.zero_add] using pre.trans call
          · exact pb.trans (congrArg pcAt (by rw [Nat.mul_succ]; omega))
      obtain ⟨b, middle, pb, rb, vb⟩ := cell
      by_cases more : j+1 < m
      · obtain ⟨ok, inc⟩ := stepFacts k r g h j (by omega) top
        obtain ⟨u, bump, pu, mu, ru, _⟩ := arithRun o _ 2 2 _ _ b pb rb ok (stepRom more)
        rw [Nat.min_eq_left (by omega : j+1 ≤ m-1)]
        refine ⟨u, ?_, pu.trans (congrArg pcAt (by omega)), Agree.weaken ru inc, vb.same mu⟩
        have run := middle.trans bump
        rw [show 2*j+hashLength h*live hole (j+1)+2=2*(j+1)+hashLength h*live hole (j+1) by omega,
            show 2*j+hashCycles h*live hole (j+1)+2=2*(j+1)+hashCycles h*live hole (j+1) by omega] at run
        exact run
      · rw [show min (j+1) (m-1) = j by omega]; exact ⟨b,middle,pb,rb,vb⟩
  obtain ⟨u,run,pu,ru,vu⟩ := loop m le_rfl
  rw [Nat.min_eq_right (by omega : m-1 ≤ m), show live hole m=m-1 by unfold live;split <;> omega,
    show 2*(m-1)+hashLength h*(m-1)=(2+hashLength h)*(m-1) by rw [Nat.add_mul]] at run pu
  rw [Nat.min_eq_right (by omega : m-1 ≤ m)] at ru
  rw [show 2*(m-1)+hashCycles h*(m-1)=(2+hashCycles h)*(m-1) by rw [Nat.add_mul]] at run
  rw [size] at vu
  exact ⟨u,run,pu,ru,vu.equiv (fun _ _ => nextBank)⟩

private theorem paths : ∀ d : Fin 16,
    let b := d.val/2
    let p := suffixPC b
    CutRom (lanePC d.val) 1 16 d.val ∧ S4.Machine.directs .opening (lanePC d.val+45) p ∧
    Site p (transOps 2 704) 3 3 ∧ CutRom (p+3) 2 8 b ∧
    Site (p+31) (transOps 3 320) 3 3 ∧ CutRom (p+34) 3 4 (b/2) ∧
    Site (p+46) (transOps 4 128) 3 3 ∧ CutRom (p+49) 4 2 (b/4) ∧
    Site (p+53) updateOps 1 1 ∧ S4.Machine.conditional .opening (p+54) 64788 .x9 .x18 false ∧
    S4.Machine.directs .opening (p+55) 69572 := by decide +kernel

private theorem dispatch (o : Oracle) (s : MachineState) (k r g q : Nat)
    (pc : s.pc = pcAt 64799) (ag : Agree (fastCellRegs k r g 1 0) s) (quot : s.getReg .x29 = W q) :
    ∃ u, DetRun o image s 4 u 4 0 ∧ u.pc = pcAt (lanePC (q%16)) ∧ u.mem = s.mem ∧
      Agree (fastCellRegs k r g 1 0) u := by
  let b := q%16
  let a := alu s .x29 (W b)
  have one : DetRun o image s 1 a 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening 64799 (by decide) s pc).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening 64799 (.ANDI .x29 .x29 15))))
    change some (alu s .x29 (s.getReg .x29 &&& BitVec.ofNat 64 (2^4-1))) = some a
    rw [quot, ← BitVec.ofNat_and, Nat.and_two_pow_sub_one_eq_mod]
  have pa : a.pc = pcAt 64800 := (congrArg (· + 4) pc).trans (Late.pc_succ 64799).symm
  let v : NRegs := fun x => if x = .x29 then some b else fastCellRegs k r g 1 0 x
  have agr : Agree v a := by
    intro x n e; unfold v at e; split at e
    next eq => subst x; cases e; exact aluGet _ _ _ (by decide)
    next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ e)
  let ops : List Op := [.shl .x29 .x29 8, .add .x29 .x29 .x27]
  have ok : okList v ops := by
    simp [ops,v,fastCellRegs,fastBaseRegs,okList,Op.ok,Op.inputs,Op.dst,Op.put]
  obtain ⟨t,two,pt,mt,rt,keep⟩ := arithRun o 64800 2 2 ops v a pa agr ok (by decide +kernel)
  have addr : t.getReg .x29 = W (b*256 + 155648) := rt .x29 _ rfl
  let u := t.setPC (pcAt (lanePC b))
  have jump : DetRun o image t 1 u 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening 64802 (by decide) t pt).trans
      (S4.Machine.stood (by decide : S4.Machine.stands .opening 64802 (.JALR .x0 .x29 448))))
    change some (t.setPC ((t.getReg .x29 + signExtend12 448) &&& ~~~1#64)) = _
    rw [addr, (by decide +kernel : ∀ z : Fin 16, (W (z.val*256+155648) + signExtend12 448) &&& ~~~1#64 = pcAt (lanePC z.val)) ⟨b, Nat.mod_lt _ (by decide)⟩]
  refine ⟨u, (one.trans two).trans jump, rfl, mt, ?_⟩
  intro x n e
  have ne : x ≠ .x29 := by rintro rfl;cases e
  exact (keep x (by simp [ops,Op.dst,ne])).trans ((aluKeep _ _ _ _ ne.symm).trans (ag _ _ e))

-- Ragged ROM & transition sites (half group 349525, m = [6, 3, 2, 1])
private theorem ragRom1 : LevelRom 69581 1 6 := by decide +kernel
private theorem ragRom2 : LevelRom 69600 2 3 := by decide +kernel
private theorem ragRom3 : LevelRom 69613 3 2 := by decide +kernel
private theorem ragRom4 : LevelRom 69622 4 1 := by decide +kernel
private theorem ragTrans2 : Site 69597 (transOps 2 224) 3 3 := by decide +kernel
private theorem ragTrans3 : Site 69610 (transOps 3 96) 3 3 := by decide +kernel
private theorem ragTrans4 : Site 69619 (transOps 4 32) 3 3 := by decide +kernel

private theorem intOff (g : Nat) :
    nodeAddress 1 (halfBase g 1 + 15) = rowAddress 1 (halfBase g 2) + 704 ∧
    nodeAddress 2 (halfBase g 2 + 7) = rowAddress 2 (halfBase g 3) + 320 ∧
    nodeAddress 3 (halfBase g 3 + 3) = rowAddress 3 (halfBase g 4) + 128 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp [nodeAddress, rowAddress, Late.gapOffset, halfBase, halfSize, S4.radix]; omega)

private theorem interiorRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (i : Index)
    (k r g : Nat) (bg : g < 349525) (group : g=i.val/48) (s : MachineState) (pc : s.pc = pcAt 64799)
    (ag : Agree (fastCellRegs k r g 1 0) s) (view : Opener.View o td ps (bank C i g 1 0) s)
    (quot : s.getReg .x29 = W (i.val/3)) :
    ∃ u, DetRun o image s 103 u 285 26 ∧ u.pc = pcAt (suffixPC (i.val/3%16/2) + 53) ∧
      Agree (fastCellRegs k r g 4 1) u ∧ Opener.View o td ps (bank C i g 5 0) u := by
  let d := i.val/3%16
  let b := d/2
  have lim : d < 16 := Nat.mod_lt _ (by decide)
  have small : b < 8 := by omega
  let p := suffixPC b
  obtain ⟨first, bridge, head2, level2, head3, level3, head4, level4, _, _, _⟩ := paths ⟨d,lim⟩
  obtain ⟨h1o, h2o, h3o⟩ := intOff g
  obtain ⟨a, dispatchRun, pa, ma, ra⟩ := dispatch o s k r g (i.val/3) pc ag quot
  have which1 (n : Nat) : needed i 1 (halfBase g 1+n) ↔ n ≠ d := by
    change i.val ≥ 16777200 ∨ 16*g+n ≠ i.val/3 ↔ n ≠ i.val/3%16
    omega
  obtain ⟨a1, r1, p1, ag1, v1⟩ := cutLevel o td ps C i k r g 1 16 d (lanePC d) (by decide) (by decide) rfl lim
    (by change 16 * g + 15 < 5592406; omega) which1 first a pa ra (view.same ma)
  have jump := liftRun o (S4.Machine.jump .opening (lanePC d+45) p a1 p1 bridge)
  let a1' := a1.setPC (pcAt p)
  have ag1' : Agree (fastCellRegs k r g 1 15) a1' := fun q x e => ag1 q x e
  have v1' : Opener.View o td ps (bank C i g 2 0) a1' := v1.same rfl
  obtain ⟨ok2, in2⟩ := transFacts k r g 1 15 704 bg.le (by decide) (by decide) h1o (by decide)
  obtain ⟨b2, t2, pb2, mb2, rb2, _⟩ := arithRun o p 3 3 _ _ a1' rfl ag1' ok2 head2
  have which2 (n : Nat) : needed i 2 (halfBase g 2+n) ↔ n ≠ b := by
    change i.val ≥ 16777200 ∨ 8*g+n ≠ i.val/6 ↔ n ≠ i.val/3%16/2
    omega
  obtain ⟨a2, r2, p2, ag2, v2⟩ := cutLevel o td ps C i k r g 2 8 b (p+3) (by decide) (by decide) rfl small
    (by change 8 * g + 7 < 2796203; omega) which2 level2 b2 pb2 (Agree.weaken rb2 in2) (v1'.same mb2)
  obtain ⟨ok3, in3⟩ := transFacts k r g 2 7 320 bg.le (by decide) (by decide) h2o (by decide)
  obtain ⟨b3, t3, pb3, mb3, rb3, _⟩ := arithRun o (p+31) 3 3 _ _ a2 p2 ag2 ok3 head3
  have which3 (n : Nat) : needed i 3 (halfBase g 3+n) ↔ n ≠ b/2 := by
    change i.val ≥ 16777200 ∨ 4*g+n ≠ i.val/12 ↔ n ≠ i.val/3%16/2/2
    omega
  obtain ⟨a3, r3, p3, ag3, v3⟩ := cutLevel o td ps C i k r g 3 4 (b/2) (p+34) (by decide) (by decide) rfl (by omega)
    (by change 4 * g + 3 < 1398102; omega) which3 level3 b3 pb3 (Agree.weaken rb3 in3) (v2.same mb3)
  obtain ⟨ok4, in4⟩ := transFacts k r g 3 3 128 bg.le (by decide) (by decide) h3o (by decide)
  obtain ⟨b4, t4, pb4, mb4, rb4, _⟩ := arithRun o (p+46) 3 3 _ _ a3 p3 ag3 ok4 head4
  have which4 (n : Nat) : needed i 4 (halfBase g 4+n) ↔ n ≠ b/4 := by
    change i.val ≥ 16777200 ∨ 2*g+n ≠ i.val/24 ↔ n ≠ i.val/3%16/2/4
    omega
  obtain ⟨u, r4, pu, agu, vu⟩ := cutLevel o td ps C i k r g 4 2 (b/4) (p+49) (by decide) (by decide) rfl (by omega)
    (by change 2 * g + 1 < 699051; omega) which4 level4 b4 pb4 (Agree.weaken rb4 in4) (v3.same mb4)
  have tot := (((((((dispatchRun.trans r1).trans jump).trans t2).trans r2).trans t3).trans r3).trans t4).trans r4
  exact ⟨u, tot, pu.trans (congrArg pcAt (by simp [p, b, d, hashLength, masked])), agu, vu⟩

private theorem raggedRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (i : Index)
    (tail : i.val ≥ 16777200) (k r : Nat) (s : MachineState) (pc : s.pc = pcAt 69581)
    (ag : Agree (fastCellRegs k r 349525 1 0) s) (view : Opener.View o td ps (bank C i 349525 1 0) s) :
    ∃ u, DetRun o image s 44 u 128 12 ∧ u.pc = pcAt 69570 ∧
      Agree (fastCellRegs k r 349525 4 0) u ∧ Opener.View o td ps (bank C i 349525 5 0) u := by
  obtain ⟨a1, r1, p1, ag1, v1⟩ := runLevel o td ps C i k r 349525 1 6 69581 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) (fun _ => Or.inl tail) ragRom1 s pc ag view
  obtain ⟨ok2, in2⟩ := transFacts k r 349525 1 5 224 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b2, t2, pb2, mb2, rb2, _⟩ := arithRun o _ 3 3 _ _ a1 p1 ag1 ok2 ragTrans2
  obtain ⟨a2, r2, p2, ag2, v2⟩ := runLevel o td ps C i k r 349525 2 3 69600 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) (fun _ => Or.inl tail) ragRom2 b2 pb2 (Agree.weaken rb2 in2) (v1.same mb2)
  obtain ⟨ok3, in3⟩ := transFacts k r 349525 2 2 96 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b3, t3, pb3, mb3, rb3, _⟩ := arithRun o _ 3 3 _ _ a2 p2 ag2 ok3 ragTrans3
  obtain ⟨a3, r3, p3, ag3, v3⟩ := runLevel o td ps C i k r 349525 3 2 69613 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) (fun _ => Or.inl tail) ragRom3 b3 pb3 (Agree.weaken rb3 in3) (v2.same mb3)
  obtain ⟨ok4, in4⟩ := transFacts k r 349525 3 1 32 le_rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b4, t4, pb4, mb4, rb4, _⟩ := arithRun o _ 3 3 _ _ a3 p3 ag3 ok4 ragTrans4
  obtain ⟨a4, r4, p4, ag4, v4⟩ := runLevel o td ps C i k r 349525 4 1 69622 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => by decide) (fun _ => Or.inl tail) ragRom4 b4 pb4 (Agree.weaken rb4 in4) (v3.same mb4)
  have jmp := liftRun o (S4.Machine.jump .opening 69624 69570 a4 p4 (by decide))
  let u := a4.setPC (pcAt 69570)
  have agU : Agree (fastCellRegs k r 349525 4 0) u := fun q x eq => ag4 q x eq
  have tot := ((((((r1.trans t2).trans r2).trans t3).trans r3).trans t4).trans r4).trans jmp
  exact ⟨u, tot, rfl, agU, v4.same rfl⟩

abbrev per := RungD.perOpen

def fastBodySteps (g : Nat) := if g = 349525 then 54 else 112
def fastBodyCycles (g : Nat) := if g = 349525 then 144 else 300
def bodyEnd (i : Nat) := if i / 48 = 349525 then 69570 else suffixPC (i / 3 % 16 / 2) + 53

private theorem fastBody (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (xs : List Index)
    (r : Nat) (i : Index) (s : MachineState) (pc : s.pc = pcAt 64789)
    (ag : Agree (fastLoaded ps.card r i.val) s) (view : Opener.View o td ps (Opener.seen xs) s) :
    let g := i.val / 48
    ∃ u, DetRun o image s (fastBodySteps g) u (fastBodyCycles g) (per i) ∧ u.pc = pcAt (bodyEnd i.val) ∧
      (∃ n, Agree (fastCellRegs ps.card r g 4 n) u) ∧ Opener.View o td ps (Opener.seen (xs ++ [i])) u := by
  intro g
  let C := Opener.seen xs
  have bi : i.val < 16777216 := i.isLt
  have bg : g ≤ 349525 := by dsimp [g]; omega
  obtain ⟨ok1, f1⟩ := fastOneHeadFacts ps.card r i.val bi
  obtain ⟨b, head, pb, mb, rb, _⟩ := arithRun o _ _ _ _ _ s pc ag ok1 fastOneHeadSite
  have agB := Agree.weaken rb f1
  have vB : Opener.View o td ps (bank C i g 1 0) b := (view.same mb).equiv (fun _ _ => before)
  have br := branchLT o b 64797 69581 g 349525 .x6 .x4 pb
    (by decide) (by decide) (by decide) (agB .x6 g rfl) (agB .x4 349525 rfl) (by omega) (by decide)
  by_cases lt : g < 349525
  · have ng : g ≠ 349525 := by omega
    simp only [if_pos lt] at br
    let c := b.setPC (pcAt 64799)
    have agC : Agree (fastCellRegs ps.card r g 1 0) c := fun q x eq => agB q x eq
    obtain ⟨u, levels, pu, agu, vu⟩ := interiorRun o td ps C i ps.card r g lt rfl c rfl agC (vB.same rfl)
      (rb .x29 (i.val/3) rfl)
    have pEq : per i = 26 := by unfold per perOpen; dsimp [g] at lt; split_ifs <;> omega
    simp only [fastBodySteps, fastBodyCycles, if_neg ng, pEq]
    have pu' : u.pc = pcAt (bodyEnd i.val) := by rw [pu, bodyEnd, if_neg (show ¬ i.val / 48 = 349525 from ng)]
    exact ⟨u, (head.trans br).trans levels, pu', ⟨1, agu⟩, vu.equiv (allDone xs i)⟩
  · have eqg : g = 349525 := by omega
    simp only [if_neg lt] at br
    let c := b.setPC (pcAt 69581)
    have agC : Agree (fastCellRegs ps.card r 349525 1 0) c := by rw [← eqg]; exact fun q x eq => agB q x eq
    have vC : Opener.View o td ps (bank C i 349525 1 0) c := by rw [← eqg]; exact vB.same rfl
    obtain ⟨u, levels, pu, agu, vu⟩ := raggedRun o td ps C i (by dsimp [g] at eqg;omega) ps.card r c rfl agC vC
    have pEq : per i = 12 := by unfold per perOpen; dsimp [g] at eqg; split_ifs <;> omega
    have vu' : Opener.View o td ps (bank C i g 5 0) u := by rw [eqg]; exact vu
    have agu' : Agree (fastCellRegs ps.card r g 4 0) u := by rw [eqg]; exact agu
    simp only [fastBodySteps, fastBodyCycles, if_pos eqg, pEq]
    have pu' : u.pc = pcAt (bodyEnd i.val) := by rw [pu, bodyEnd, if_pos (show i.val / 48 = 349525 from eqg)]
    exact ⟨u, (head.trans br).trans levels, pu', ⟨0, agu'⟩, vu'.equiv (allDone xs i)⟩

def fastEdgePC (k r : Nat) := if r = k then 69572 else 64788

private theorem fastNextOK (k r g n : Nat) (br : r < k) :
    let v := fastCellRegs k r g 4 n
    okList v updateOps ∧ Includes (fastBaseRegs k (r + 1)) (finalRegs v updateOps) := by
  constructor
  · simp [updateOps, fastCellRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
  · intro reg n e; cases reg <;>
      simp_all [updateOps, fastCellRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] <;> omega

private theorem fastIteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br : r < ps.card)
    (s : MachineState) (pc : s.pc = pcAt 64788) (ag : Agree (fastBaseRegs ps.card r) s)
    (mem : Opener.View o td ps (Opener.seen ((indices ps).take r)) s) :
    let i := S4.recordIndex ps r
    ∃ t n c, DetRun o image s n t c (per i) ∧ n ≤ 116 ∧ c ≤ 303 + (if r + 1 = ps.card then 1 else 0) ∧
      t.pc = pcAt (fastEdgePC ps.card (r + 1)) ∧ Agree (fastBaseRegs ps.card (r + 1)) t ∧
      Opener.View o td ps (Opener.seen ((indices ps).take (r + 1))) t := by
  intro i
  obtain ⟨first, ip, same, loaded⟩ := fastIndexLoad o td ps r br s _ mem ag pc
  obtain ⟨v, body, atEnd, ⟨nn, state⟩, updated⟩ := fastBody o td ps ((indices ps).take r) r i _ ip loaded (mem.same same)
  obtain ⟨ok, forms⟩ := fastNextOK ps.card r (i.val / 48) nn br
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have hr : r < (indices ps).length := by simpa [indices] using br
  have xs : ((indices ps).take r) ++ [i] = (indices ps).take (r + 1) := by
    rw [List.take_succ_eq_append_getElem hr]; change _ ++ [(indices ps)[r]?.getD _] = _
    rw [List.getElem?_eq_getElem hr]; rfl
  rw [xs] at updated
  have cmpOf (w : MachineState) (ready : Agree (fastBaseRegs ps.card (r + 1)) w) :
      ((w.getReg .x9 == w.getReg .x18) == false) = decide (r + 1 ≠ ps.card) := by
    have cur := ready .x9 (indexBase + 8 * (r + 1)) rfl
    have fin := ready .x18 (ps.card * 2^3 + indexBase) rfl
    rw [show ps.card * 2^3 + indexBase = indexBase + 8 * ps.card by rw [show (2 : Nat)^3 = 8 from rfl]; omega] at fin
    rw [cur, fin, S4.Machine.eqNatural _ _ (by unfold indexBase; omega) (by unfold indexBase; omega)]
    by_cases last : r + 1 = ps.card
    · rw [decide_eq_true (show indexBase + 8 * (r + 1) = indexBase + 8 * ps.card by omega)]; simp [last]
    · rw [decide_eq_false (show ¬indexBase + 8 * (r + 1) = indexBase + 8 * ps.card by omega)]; simp [last]
  by_cases rg : i.val / 48 = 349525
  · -- ragged group: shared latch at 69570, far jump back to the head
    have pE : v.pc = pcAt 69570 := by rw [atEnd, bodyEnd, if_pos rg]
    obtain ⟨w, inc, edge, nm, post, _⟩ := arithRun o 69570 1 1 updateOps _ v pE state ok
      (by decide +kernel : Site 69570 updateOps 1 1)
    have ready := Agree.weaken post forms
    have ctrl := S4.Machine.branch .opening 69571 69577 .x9 .x18 false (by decide) w edge
    rw [cmpOf w ready] at ctrl
    have all := ((first.trans body).trans inc)
    by_cases e : r + 1 = ps.card
    · let z := w.setPC (pcAt 69572)
      have last : DetRun o image w 1 z 1 0 := by apply liftRun; simp [z, e] at ctrl ⊢; exact ctrl
      refine ⟨z, 1 + fastBodySteps (i.val / 48) + 1 + 1, 1 + fastBodyCycles (i.val / 48) + 1 + 1, ?_, ?_, ?_, ?_, ready, updated.same nm⟩
      · simpa only [Nat.zero_add, Nat.add_zero] using all.trans last
      · unfold fastBodySteps; split <;> omega
      · unfold fastBodyCycles; split_ifs <;> omega
      · simp only [fastEdgePC, if_pos e]; rfl
    · let z1 := w.setPC (pcAt 69577)
      have c1 : DetRun o image w 1 z1 1 0 := by apply liftRun; simp [z1, e] at ctrl ⊢; exact ctrl
      have c2 := liftRun o (S4.Machine.jump .opening 69577 64788 z1 rfl (by decide))
      refine ⟨z1.setPC (pcAt 64788), 1 + fastBodySteps (i.val / 48) + 1 + 1 + 1, 1 + fastBodyCycles (i.val / 48) + 1 + 1 + 1,
        ?_, ?_, ?_, ?_, fun q x eq => ready q x eq, updated.same nm⟩
      · simpa only [Nat.zero_add, Nat.add_zero] using (all.trans c1).trans c2
      · unfold fastBodySteps; split <;> omega
      · unfold fastBodyCycles; split_ifs <;> omega
      · simp only [fastEdgePC, if_neg e]; rfl
  · -- complete group: per-lane latch, branch straight back to the head
    let d := i.val / 3 % 16
    have lim : d < 16 := Nat.mod_lt _ (by decide)
    obtain ⟨_, _, _, _, _, _, _, _, site99, cond100, dir101⟩ := paths ⟨d, lim⟩
    let b := d / 2
    have pE : v.pc = pcAt (suffixPC (i.val / 3 % 16 / 2) + 53) := by rw [atEnd, bodyEnd, if_neg rg]
    obtain ⟨w, inc, edge, nm, post, _⟩ := arithRun o (suffixPC b + 53) 1 1 updateOps _ v pE state ok site99
    have ready := Agree.weaken post forms
    have edge' : w.pc = pcAt (suffixPC b + 54) := edge.trans (congrArg pcAt (by omega))
    have ctrl := S4.Machine.branch .opening (suffixPC b + 54) 64788 .x9 .x18 false cond100 w edge'
    rw [cmpOf w ready] at ctrl
    have all := ((first.trans body).trans inc)
    by_cases e : r + 1 = ps.card
    · let z1 := w.setPC (pcAt (suffixPC b + 55))
      have c1 : DetRun o image w 1 z1 1 0 := by apply liftRun; simp [e] at ctrl; exact ctrl
      have c2 := liftRun o (S4.Machine.jump .opening (suffixPC b + 55) 69572 z1 rfl dir101)
      refine ⟨z1.setPC (pcAt 69572), 1 + fastBodySteps (i.val / 48) + 1 + 1 + 1, 1 + fastBodyCycles (i.val / 48) + 1 + 1 + 1,
        ?_, ?_, ?_, ?_, fun q x eq => ready q x eq, updated.same nm⟩
      · simpa only [Nat.zero_add, Nat.add_zero] using (all.trans c1).trans c2
      · unfold fastBodySteps; split <;> omega
      · unfold fastBodyCycles; split_ifs <;> omega
      · simp only [fastEdgePC, if_pos e]; rfl
    · let z := w.setPC (pcAt 64788)
      have last : DetRun o image w 1 z 1 0 := by apply liftRun; simp [z, e] at ctrl ⊢; exact ctrl
      refine ⟨z, 1 + fastBodySteps (i.val / 48) + 1 + 1, 1 + fastBodyCycles (i.val / 48) + 1 + 1, ?_, ?_, ?_, ?_, ready, updated.same nm⟩
      · simpa only [Nat.zero_add, Nat.add_zero] using all.trans last
      · unfold fastBodySteps; split <;> omega
      · unfold fastBodyCycles; split_ifs <;> omega
      · simp only [fastEdgePC, if_neg e]; rfl

theorem ordFinish (k : Nat) : Includes (finishRegs k) (ordRegs k k) := by
  intro reg n e; cases reg <;> simp_all [finishRegs, ordRegs, fastBaseRegs]
theorem fastFinish (k : Nat) : Includes (finishRegs k) (fastBaseRegs k k) := by
  intro reg n e; cases reg <;> simp_all [finishRegs, fastBaseRegs]

private def fastBatchCount (xs : List Index) := (xs.map per).sum
private theorem fastCountBatch (ps : Positions) : fastBatchCount (indices ps) = RungD.openCalls ps := by
  have eqv : (↑(indices ps) : Multiset Index) = ps.val := Finset.sort_eq _ _
  change _ = (ps.val.map per).sum; rw [← eqv]; rfl

/-! ### Ordinary mode: copy each opened leaf triple into the trapdoor leaf area after the main loop. -/
def ordEdgePC (k r : Nat) := if r = k then 69666 else 69628

private theorem ordNextOK (k r i : Nat) (br : r < k) :
    okList (fastAfterCopy k r i) updateOps ∧ Includes (ordRegs k (r + 1)) (finalRegs (fastAfterCopy k r i) updateOps) := by
  constructor
  · simp [updateOps, fastAfterCopy, ordRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
  · intro reg n e; cases reg <;>
      simp_all [updateOps, fastAfterCopy, ordRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] <;> omega

private theorem ordIteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (A : List Index) (r : Nat) (br : r < ps.card)
    (s : MachineState) (pc : s.pc = pcAt 69628) (ag : Agree (ordRegs ps.card r) s)
    (mem : Opener.View o td ps (Opener.withLeaves A ((indices ps).take r)) s) :
    ∃ t, DetRun o image s 38 t 44 0 ∧ t.pc = pcAt (ordEdgePC ps.card (r + 1)) ∧ Agree (ordRegs ps.card (r + 1)) t ∧
      Opener.View o td ps (Opener.withLeaves A ((indices ps).take (r + 1))) t := by
  let i := S4.recordIndex ps r
  obtain ⟨first, ip, same, loaded⟩ := ordIndexLoad o td ps r br s _ mem ag pc
  obtain ⟨v, body, atEnd, state, updated⟩ := fastCopyHead o td ps i _ r _ ip loaded (mem.same same)
  obtain ⟨ok, forms⟩ := ordNextOK ps.card r i.val br
  obtain ⟨w, inc, edge, nm, post, _⟩ := arithRun o 69664 1 1 updateOps _ v atEnd state ok
    (by decide +kernel : Site 69664 updateOps 1 1)
  have ready := Agree.weaken post forms
  have ctrl := S4.Machine.branch .opening 69665 69628 .x9 .x18 false (by decide) w edge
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
  let z := w.setPC (pcAt (ordEdgePC ps.card (r + 1)))
  have last : DetRun o image w 1 z 1 0 := by
    apply liftRun
    by_cases e : r + 1 = ps.card <;> simp [z, ordEdgePC, e] at ctrl ⊢ <;> exact ctrl
  have hr : r < (indices ps).length := by simpa [indices] using br
  have xs : ((indices ps).take r) ++ [i] = (indices ps).take (r + 1) := by
    rw [List.take_succ_eq_append_getElem hr]; change _ ++ [(indices ps)[r]?.getD _] = _
    rw [List.getElem?_eq_getElem hr]; rfl
  have view : Opener.View o td ps (Opener.withLeaves A ((indices ps).take (r + 1))) w :=
    (updated.equiv (Opener.copiedStep A _ i)).same nm |>.equiv (fun h j => by rw [xs])
  refine ⟨z, ?_, rfl, ready, view.same rfl⟩
  have all := ((first.trans body).trans inc).trans last
  simpa only [Nat.zero_add, Nat.add_zero] using all

def copyInitOps : List Op := [.pos .x3 .x0 3, .pos .x30 .x0 276, .shl .x6 .x16 3, .sub .x9 .x18 .x6]
theorem copyInitSite : Site 69422 copyInitOps 4 4 := by decide +kernel
def modeRegs (k : Nat) : NRegs := fun q => if q = .x6 then some 128 else fastBaseRegs k k q
theorem copyInitFacts (k : Nat) (bk : k ≤ 16777216) :
    okList (modeRegs k) copyInitOps ∧ Includes (ordRegs k 0) (finalRegs (modeRegs k) copyInitOps) := by
  constructor
  · simp [copyInitOps, modeRegs, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro reg n e; cases reg <;>
      simp_all [copyInitOps, modeRegs, ordRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, indexBase] <;> omega
theorem modeFacts (k : Nat) :
    okList (fastBaseRegs k k) [.pos .x6 .x0 128] ∧ Includes (modeRegs k) (finalRegs (fastBaseRegs k k) [.pos .x6 .x0 128]) := by
  constructor
  · simp [fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number]
  · intro reg n e; cases reg <;>
      simp_all [modeRegs, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number]

theorem fastLoopRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (non : 0 < ps.card) (s : MachineState)
    (pc : s.pc = pcAt 64766) (ag : Agree (finalRegs (abi ps.card) initOps) s)
    (mem : Opener.View o td ps (Opener.seen []) s) :
    ∃ t n c C, DetRun o image s n t c (RungD.openCalls ps) ∧
      n ≤ 160 * ps.card + 50 ∧ (ps.card = 128 → c ≤ 303 * ps.card + 25) ∧
      t.pc = pcAt (if ps.card = 128 then 69574 else 37951) ∧ Agree (finishRegs ps.card) t ∧ Opener.View o td ps C t ∧
      (∀ h j, Opener.seen (indices ps) h j → C h j) ∧ (ps.card ≠ 128 → ∀ h j, Opener.full (indices ps) h j → C h j) := by
  obtain ⟨okI, fI⟩ := fastInitOK ps.card
  obtain ⟨a, init, pa, ma, ra, _⟩ := arithRun o 64766 22 22 fastInitOps _ s pc ag okI fastInitSite
  let k := ps.card; let xs := indices ps
  have hk : k = ps.card := rfl
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have lenx : xs.length = k := Finset.length_sort ..
  -- All nonempty requests now share one loop, including mixed batches.
  let l := a
  have agL : Agree (fastBaseRegs k 0) l := fun reg x e => Agree.weaken ra fI reg x e
  have viewL : Opener.View o td ps (Opener.seen (xs.take 0)) l := mem.same ma
  have ind (r : Nat) (br : r ≤ k) : ∃ t n c, DetRun o image l n t c (fastBatchCount (xs.take r)) ∧
      n ≤ 116 * r ∧ c ≤ 303 * r + (if r = k then 1 else 0) ∧ t.pc = pcAt (fastEdgePC k r) ∧ Agree (fastBaseRegs k r) t ∧
      Opener.View o td ps (Opener.seen (xs.take r)) t := by
    induction r with
    | zero =>
      refine ⟨l, 0, 0, DetRun.refl o image l, by decide, Nat.zero_le _, ?_, agL, viewL⟩
      simp only [fastEdgePC, k, if_neg (by omega : ¬0 = ps.card)]; exact pa
    | succ r ih =>
      obtain ⟨u, n, c, prior, ns, cs, ip, regs, known⟩ := ih (by omega)
      have lt : r < k := by omega
      rw [fastEdgePC, if_neg (by omega : r ≠ k)] at ip
      obtain ⟨t, n', c', step, nb, cb, out, ready, view⟩ := fastIteration o td ps r lt u ip regs known
      rw [if_neg (show ¬ r = k by omega)] at cs
      have hx : r < xs.length := by omega
      have pick : xs[r] = S4.recordIndex ps r :=
        (show (xs[r]?).getD ⟨0, by decide⟩ = xs[r] by rw [List.getElem?_eq_getElem hx]; rfl).symm
      have count : fastBatchCount (xs.take (r+1)) = fastBatchCount (xs.take r) + per (S4.recordIndex ps r) := by
        rw [List.take_succ_eq_append_getElem hx, pick]; simp [fastBatchCount]
      rw [count]
      refine ⟨_, _, _, prior.trans step, ?_, ?_, out, ready, view⟩
      · omega
      · split <;> split at cb <;> omega
  obtain ⟨w, n, c, whole, ns, cs, finalPC, ready, known⟩ := ind k le_rfl
  rw [if_pos rfl] at cs
  rw [List.take_of_length_le lenx.le] at whole known
  have pcM : w.pc = pcAt 69572 := by simpa [fastEdgePC] using finalPC
  rw [fastCountBatch] at whole
  obtain ⟨okM, fM⟩ := modeFacts k
  obtain ⟨m, mr, pm, mm, rm, _⟩ := arithRun o 69572 1 1 [.pos .x6 .x0 128] _ w pcM ready okM (by decide +kernel)
  have agM := Agree.weaken rm fM
  have ctrl := S4.Machine.branch .opening 69573 69422 .x16 .x6 false (by decide) m pm
  have cmp : ((m.getReg .x16 == m.getReg .x6) == false) = decide (k ≠ 128) := by
    rw [agM .x16 k rfl, agM .x6 128 rfl, S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases b : k = 128 <;> simp [b]
  rw [cmp] at ctrl
  have known' := known.same mm
  by_cases batch : k = 128
  · -- batch: fall through to the cleanup
    have c1 : DetRun o image m 1 (m.setPC (pcAt 69574)) 1 0 := liftRun o (by simpa [batch] using ctrl)
    let m1 := m.setPC (pcAt 69574)
    have agB : Agree (fastBaseRegs k k) m1 := fun q x eq => by
      have hq : q ≠ .x6 := by rintro rfl; cases eq
      exact agM q x (by simp only [modeRegs, if_neg hq]; exact eq)
    have agT : Agree (finishRegs k) m1 := fun q x eq => (Agree.weaken agB (fastFinish k)) q x eq
    have fullRun := ((init.trans whole).trans mr).trans c1
    refine ⟨m1, 22 + n + 1 + 1, 22 + c + 1 + 1, Opener.seen xs, ?_, by omega,
      fun _ => by omega,
      ?_, agT, known'.same rfl, fun _ _ p => p, fun nb => (nb batch).elim⟩
    · simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using fullRun
    · rw [if_pos (show ps.card = 128 from batch)] <;> rfl
  · -- ordinary: copy the leaf triple of every opened index, then clean up
    have c1 : DetRun o image m 1 (m.setPC (pcAt 69422)) 1 0 := liftRun o (by simpa [batch] using ctrl)
    let m1 := m.setPC (pcAt 69422)
    obtain ⟨okP, fP⟩ := copyInitFacts k len
    obtain ⟨b, pre0, pb, mb, rb0, _⟩ := arithRun o 69422 4 4 copyInitOps _ m1 rfl (fun q x eq => agM q x eq) okP copyInitSite
    have jc := liftRun o (S4.Machine.jump .opening 69426 69628 b pb (by decide))
    let b0 := b.setPC (pcAt 69628)
    have start0 : Opener.View o td ps (Opener.withLeaves xs (xs.take 0)) b :=
      ((known'.same rfl).same mb).equiv (fun h j => by simpa using Opener.noLeaves xs h j)
    have start : Opener.View o td ps (Opener.withLeaves xs (xs.take 0)) b0 := start0.same rfl
    have cind (r : Nat) (br : r ≤ k) : ∃ t, DetRun o image b0 (38 * r) t (44 * r) 0 ∧ t.pc = pcAt (ordEdgePC k r) ∧
        Agree (ordRegs k r) t ∧ Opener.View o td ps (Opener.withLeaves xs (xs.take r)) t := by
      induction r with
      | zero =>
        refine ⟨b0, DetRun.refl o image b0, ?_, fun q x eq => Agree.weaken rb0 fP q x eq, start⟩
        simp only [ordEdgePC, k, if_neg (by omega : ¬0 = ps.card)]; rfl
      | succ r ih =>
        obtain ⟨u, pre', ip, regs, view⟩ := ih (by omega)
        have lt : r < k := by omega
        rw [ordEdgePC, if_neg (by omega : r ≠ k)] at ip
        obtain ⟨t, step, out, ready', view'⟩ := ordIteration o td ps xs r lt u ip regs view
        exact ⟨t, by simpa only [Nat.mul_succ, Nat.add_zero] using pre'.trans step, out, ready', view'⟩
    obtain ⟨e, cl0, pe, re, ve⟩ := cind k le_rfl
    rw [List.take_of_length_le lenx.le] at ve
    have pe' : e.pc = pcAt 69666 := by simpa [ordEdgePC] using pe
    have jEnd := liftRun o (S4.Machine.jump .opening 69666 37951 e pe' (by decide))
    let t := e.setPC (pcAt 37951)
    have agT : Agree (finishRegs k) t := fun q x eq => (Agree.weaken re (ordFinish k)) q x eq
    have fullRun := ((((((init.trans whole).trans mr).trans c1).trans pre0).trans jc).trans cl0).trans jEnd
    refine ⟨t, 22 + n + 1 + 1 + 4 + 1 + 38 * k + 1, 22 + c + 1 + 1 + 4 + 1 + 44 * k + 1, Opener.full xs, ?_,
      by omega, fun h => (batch h).elim, ?_, agT, ve.same rfl, fun _ _ p => Opener.seenFull p, fun _ _ _ p => p⟩
    · simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using fullRun
    · rw [if_neg (show ¬ps.card = 128 from batch)] <;> rfl

end CommitGolfCandidate.RungD.Opener
