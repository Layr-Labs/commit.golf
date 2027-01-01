import CommitGolfCandidate.RDOpenFast
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
/-! # The batch loop at 72064: one lane per index residue modulo 48

`REMU` by 48 replaces the division by 3, the group shift and the triple mask. The remainder selects
one of 48 lanes, and i - i%48 = 48g gives every address offset by shifts. Each lane ends with its own
copy of the loop head. The ragged group (indices from 16777200) never enters a lane: the request is
sorted, so a scan from its end removes those records, and the loop at 71003 opens them afterwards. -/
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree NRegs number alu aluGet aluKeep)
open S4.Machine (W Code Runs Safe indexBase proofBase valueBase)
open S4.Open (indices)
open Late (pcAt rowBase levelCount)

def tilePC (m : Nat) := 72102 + 128*m
def tileMath : List Op := [.sub .x7 .x19 .x29, .shl .x28 .x7 1, .shl .x21 .x7 2, .shl .x20 .x7 3, .shl .x19 .x7 4,
  .add .x7 .x20 .x21, .shl .x7 .x7 3, .sub .x7 .x7 .x21, .pos .x29 .x29 571, .shl .x29 .x29 9]
def HeadRom (p : Nat) : Prop :=
  p + 13 ≤ Code.opening.count ∧ S4.Machine.listed .opening p [.LD .x19 .x9 0] ∧
  S4.Machine.stands .opening (p+1) (.REMU .x29 .x19 .x3) ∧ Site (p+2) tileMath 10 10 ∧
  S4.Machine.stands .opening (p+12) (.JALR .x0 .x29 152)
instance (p) : Decidable (HeadRom p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
def TileRom (p d : Nat) : Prop :=
  LaneRom p d ∧ Site (p+89) updateOps 1 1 ∧ S4.Machine.conditional .opening (p+90) (p+104) .x9 .x18 true ∧
  HeadRom (p+91) ∧ p+104 < Code.opening.count ∧ S4.Machine.stands .opening (p+104) (.JALR .x0 .x24 2172)
instance (p d) : Decidable (TileRom p d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Four consecutive lanes. One declaration per block keeps the kernel's peak memory low. -/
def TileBlock (a : Nat) : Prop := ∀ j : Fin 4, TileRom (tilePC (4*a+j.val)) ((4*a+j.val)/3)
instance (a) : Decidable (TileBlock a) := inferInstanceAs (Decidable (∀ _ : Fin 4, _))
private theorem tiles0 : TileBlock 0 := by decide +kernel
private theorem tiles1 : TileBlock 1 := by decide +kernel
private theorem tiles2 : TileBlock 2 := by decide +kernel
private theorem tiles3 : TileBlock 3 := by decide +kernel
private theorem tiles4 : TileBlock 4 := by decide +kernel
private theorem tiles5 : TileBlock 5 := by decide +kernel
private theorem tiles6 : TileBlock 6 := by decide +kernel
private theorem tiles7 : TileBlock 7 := by decide +kernel
private theorem tiles8 : TileBlock 8 := by decide +kernel
private theorem tiles9 : TileBlock 9 := by decide +kernel
private theorem tiles10 : TileBlock 10 := by decide +kernel
private theorem tiles11 : TileBlock 11 := by decide +kernel
private theorem tileBlocks (a : Nat) (h : a < 12) : TileBlock a := by
  interval_cases a
  · exact tiles0
  · exact tiles1
  · exact tiles2
  · exact tiles3
  · exact tiles4
  · exact tiles5
  · exact tiles6
  · exact tiles7
  · exact tiles8
  · exact tiles9
  · exact tiles10
  · exact tiles11
private theorem tiles (m : Fin 48) : TileRom (tilePC m.val) (m.val/3) := by
  have t := tileBlocks (m.val/4) (by have := m.isLt; omega) ⟨m.val%4, Nat.mod_lt _ (by decide)⟩
  dsimp only at t
  rw [show 4*(m.val/4)+m.val%4 = m.val by omega] at t; exact t
private theorem firstHead : HeadRom 72073 := by decide +kernel

private theorem remW (n k : Nat) (h : 0<k) (bn:n<2^64) (bk:k<2^64) : rv64_remu (W n) (W k)=W (n%k) := by
  have ne : W k≠0#64 := by intro eq;have:=S4.Machine.wordNumber bk (by decide : 0<2^64) (show W k=W 0 from eq);omega
  unfold rv64_remu;rw [if_neg (by simpa only [beq_iff_eq] using ne)];apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bn,Nat.mod_eq_of_lt bk,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) bn)]

def remRegs (k : Mode) (r i : Nat) : NRegs := fun q => if q = .x29 then some (i % 48) else fastLoaded k r i q
private theorem tileMathFacts (k : Mode) (r i : Nat) (bi : i < 16777216) :
    okList (remRegs k r i) tileMath ∧ Includes (preCellRegs k r (i / 48)) (finalRegs (remRegs k r i) tileMath) := by
  constructor
  · simp [tileMath, remRegs, fastLoaded, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, finalRegs, number] <;> omega
  · intro q v e; cases q <;>
      simp [tileMath, preCellRegs, remRegs, fastLoaded, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at e ⊢ <;> omega
private theorem tileMathJump (k : Mode) (r i : Nat) :
    finalRegs (remRegs k r i) tileMath .x29 = some ((i % 48 + 571) * 2^9) := rfl

/-- Load a record and jump to its lane: 13 instructions, 16 cycles. -/
private theorem tileHead (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (k : Mode) (v48 : k.v = 48) (r p : Nat) (br : r < ps.card)
    (s : MachineState) (C : Cover) (mem : Opener.View o td ps C s) (ag : Agree (fastBaseRegs k r) s)
    (pc : s.pc = pcAt p) (rom : HeadRom p) :
    let i := S4.recordIndex ps r
    ∃ u, DetRun o image s 13 u 16 0 ∧ u.pc = pcAt (tilePC (i.val % 48)) ∧ u.mem = s.mem ∧
      Agree (preCellRegs k r (i.val / 48)) u := by
  intro i
  obtain ⟨lim, ldSite, remSite, mathSite, jumpSite⟩ := rom
  have bi : i.val < 16777216 := i.isLt
  obtain ⟨first, pa, ma, loaded⟩ := fastIndexLoad o td ps k p r br s C mem ag pc (by omega) ldSite
  generalize alu s .x19 (W (S4.recordIndex ps r).val) = a at first pa ma loaded
  let b := alu a .x29 (W (i.val % 48))
  have second : DetRun o image a 1 b 4 0 := by
    have h := DetRun.step (oracle := o) (s' := b)
      ((S4.Machine.fetched .opening (p+1) (by omega) a pa).trans (S4.Machine.stood remSite)) (by
        change some (alu a .x29 (rv64_remu (a.getReg .x19) (a.getReg .x3))) = some b
        rw [loaded .x19 i.val rfl, loaded .x3 k.v rfl, v48, remW _ _ (by decide) (by omega) (by decide)])
    exact h
  have pb : b.pc = pcAt (p+2) := (congrArg (· + 4) pa).trans (Late.pc_succ _).symm
  have agB : Agree (remRegs k r i.val) b := by
    intro q x e; unfold remRegs at e; split at e
    next eq => subst q; cases e; exact aluGet _ _ _ (by decide)
    next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (loaded _ _ e)
  obtain ⟨ok, inc⟩ := tileMathFacts k r i.val bi
  obtain ⟨c, third, pc3, mc, rc, _⟩ := arithRun o (p+2) 10 10 tileMath _ b pb agB ok mathSite
  have addr : c.getReg .x29 = W ((i.val % 48) * 512 + 292352) := by
    rw [rc .x29 _ (tileMathJump k r i.val), show (i.val % 48 + 571) * 2^9 = (i.val % 48) * 512 + 292352 by omega]
  let u := c.setPC (pcAt (tilePC (i.val % 48)))
  have last : DetRun o image c 1 u 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (p+12) (by omega) c pc3).trans (S4.Machine.stood jumpSite))
    change some (c.setPC ((c.getReg .x29 + signExtend12 152) &&& ~~~1#64)) = _
    rw [addr, (by decide +kernel : ∀ z : Fin 48, (W (z.val*512+292352) + signExtend12 152) &&& ~~~1#64 = pcAt (tilePC z.val)) ⟨i.val % 48, Nat.mod_lt _ (by decide)⟩]
  have mb : b.mem = a.mem := rfl
  exact ⟨u, ((first.trans second).trans third).trans last, rfl, mc.trans (mb.trans ma),
    fun q x e => Agree.weaken rc inc q x e⟩

private theorem endCmp (w : MachineState) (k : Mode) (r : Nat) (hr : r ≤ 16777216) (he : k.e ≤ 16777216)
    (ready : Agree (fastBaseRegs k r) w) : (w.getReg .x9 == w.getReg .x18) = decide (r = k.e) := by
  have cur := ready .x9 (indexBase + 8 * r) rfl
  have fin := ready .x18 (k.e * 2^3 + indexBase) rfl
  rw [show k.e * 2^3 + indexBase = indexBase + 8 * k.e by rw [show (2 : Nat)^3 = 8 from rfl]; omega] at fin
  rw [cur, fin, S4.Machine.eqNatural _ _ (by unfold indexBase; omega) (by unfold indexBase; omega)]
  exact decide_eq_decide.mpr (by omega)

/-- One interior record, up to the latch of its lane. -/
private theorem tileRecord (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (k : Mode) (v48 : k.v = 48) (r p : Nat) (br : r < ps.card)
    (small : (S4.recordIndex ps r).val < 16777200) (s : MachineState) (rom : HeadRom p) (pc : s.pc = pcAt p)
    (ag : Agree (fastBaseRegs k r) s) (mem : Opener.View o td ps (Opener.seen ((indices ps).take r)) s) :
    ∃ w a d, TileRom a d ∧ DetRun o image s 103 w 288 26 ∧ w.pc = pcAt (a + 90) ∧ Agree (fastBaseRegs k (r + 1)) w ∧
      Opener.View o td ps (Opener.seen ((indices ps).take (r + 1))) w := by
  let i := S4.recordIndex ps r
  let g := i.val / 48
  have bi : i.val < 16777200 := small
  have bg : g < 349525 := by dsimp [g]; omega
  obtain ⟨a, head, pa, ma, ra⟩ := tileHead o td ps k v48 r p br s _ mem ag pc rom
  have tr := tiles ⟨i.val % 48, Nat.mod_lt _ (by decide)⟩
  have lane : TileRom (tilePC (i.val % 48)) (i.val / 3 % 16) := by
    rw [show i.val / 3 % 16 = i.val % 48 / 3 by omega]; exact tr
  have start : Opener.View o td ps (bank (Opener.seen ((indices ps).take r)) i g 1 0) a := (mem.same ma).equiv (fun _ _ => before)
  obtain ⟨u, body, pu, au, vu⟩ := laneRun o td ps _ i k r g _ bg rfl lane.1 a pa ra start
  obtain ⟨ok, forms⟩ := fastNextOK k r g _
  obtain ⟨w, inc, pw, mw, rw', _⟩ := arithRun o _ 1 1 updateOps _ u pu au ok lane.2.1
  refine ⟨w, _, _, lane, (head.trans body).trans inc, pw, Agree.weaken rw' forms, ?_⟩
  have v := (vu.equiv (allDone _ i)).same mw
  rw [takeNext ps r br] at v; exact v

/-- All interior records below `k.e`, then the exit jump through x24. -/
private theorem tileLoop (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (k : Mode) (v48 : k.v = 48) (pos : 0 < k.e) (ek : k.e ≤ ps.card)
    (small : ∀ r, r < k.e → (S4.recordIndex ps r).val < 16777200) (dest : Nat)
    (out : (W k.q + signExtend12 2172) &&& ~~~1#64 = pcAt dest) (s : MachineState) (pc : s.pc = pcAt 72073)
    (ag : Agree (fastBaseRegs k 0) s) (mem : Opener.View o td ps (Opener.seen ((indices ps).take 0)) s) :
    ∃ t n, DetRun o image s n t (289 * k.e + 1) (fastBatchCount ((indices ps).take k.e)) ∧ n ≤ 104 * k.e + 1 ∧ t.pc = pcAt dest ∧
      Agree (fastBaseRegs k k.e) t ∧ Opener.View o td ps (Opener.seen ((indices ps).take k.e)) t := by
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have calls (r : Nat) (br : r < k.e) : fastBatchCount ((indices ps).take (r + 1)) = fastBatchCount ((indices ps).take r) + 26 := by
    rw [countNext ps r (by omega), show per (S4.recordIndex ps r) = 26 from if_neg (by have := small r br; omega)]
  have ind (r : Nat) (br : r < k.e) : ∃ u p, HeadRom p ∧ DetRun o image s (104 * r) u (289 * r) (fastBatchCount ((indices ps).take r)) ∧
      u.pc = pcAt p ∧ Agree (fastBaseRegs k r) u ∧ Opener.View o td ps (Opener.seen ((indices ps).take r)) u := by
    induction r with
    | zero => exact ⟨s, 72073, firstHead, DetRun.refl o image s, pc, ag, mem⟩
    | succ r ih =>
      obtain ⟨u, p, rom, prior, ip, regs, view⟩ := ih (by omega)
      obtain ⟨w, a, d, lane, step, pw, ready, view'⟩ := tileRecord o td ps k v48 r p (by omega) (small r (by omega)) u rom ip regs view
      have ctrl := liftRun o (S4.Machine.branch .opening (a+90) (a+104) .x9 .x18 true lane.2.2.1 w pw)
      rw [endCmp w k (r+1) (by omega) (by omega) ready, decide_eq_false (show ¬ r + 1 = k.e by omega)] at ctrl
      refine ⟨w.setPC (pcAt (a+91)), a+91, lane.2.2.2.1, ?_, rfl, fun q x e => ready q x e, view'.same rfl⟩
      have all := (prior.trans step).trans ctrl
      rw [calls r (by omega)]
      rw [show 104 * (r + 1) = 104 * r + 103 + 1 by omega, show 289 * (r + 1) = 289 * r + 288 + 1 by omega]
      exact all
  obtain ⟨u, p, rom, prior, ip, regs, view⟩ := ind (k.e - 1) (by omega)
  obtain ⟨w, a, d, lane, step, pw, ready, view'⟩ := tileRecord o td ps k v48 (k.e - 1) p (by omega) (small _ (by omega)) u rom ip regs view
  have more := calls (k.e - 1) (by omega)
  rw [show k.e - 1 + 1 = k.e by omega] at ready view' more
  have ctrl := liftRun o (S4.Machine.branch .opening (a+90) (a+104) .x9 .x18 true lane.2.2.1 w pw)
  rw [endCmp w k k.e (by omega) (by omega) ready, decide_eq_true rfl] at ctrl
  let z := w.setPC (pcAt (a+104))
  have hop : DetRun o image z 1 (z.setPC (pcAt dest)) 1 0 := by
    apply DetRun.step1 ((S4.Machine.fetched .opening (a+104) lane.2.2.2.2.1 z rfl).trans (S4.Machine.stood lane.2.2.2.2.2))
    change some (z.setPC ((w.getReg .x24 + signExtend12 2172) &&& ~~~1#64)) = _
    rw [ready .x24 k.q rfl, out]
  refine ⟨z.setPC (pcAt dest), 104 * (k.e - 1) + 103 + 1 + 1, ?_, by omega, rfl, fun q x e => ready q x e, view'.same rfl⟩
  have all := ((prior.trans step).trans ctrl).trans hop
  rw [more, show 289 * k.e + 1 = 289 * (k.e - 1) + 288 + 1 + 1 by omega]
  exact all

/-! ### The scan for ragged records at the end of the request -/
def scanMath : List Op := [.shl .x19 .x19 4]
def ScanRom (p : Nat) : Prop :=
  p + 4 ≤ Code.opening.count ∧ S4.Machine.listed .opening p [.LD .x19 .x18 4088] ∧ Site (p+1) scanMath 1 1 ∧
  S4.Machine.stands .opening (p+2) (.BLTU .x19 .x4 8) ∧ S4.Machine.directs .opening (p+3) 72086
instance (p) : Decidable (ScanRom p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem scanStep (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (k : Mode) (p : Nat) (rom : ScanRom p) (pos : 0 < k.e) (ek : k.e ≤ ps.card)
    (s : MachineState) (C : Cover) (mem : Opener.View o td ps C s) (ag : Agree (fastBaseRegs k 0) s) (pc : s.pc = pcAt p) :
    ∃ t, t.mem = s.mem ∧ Agree (fastBaseRegs k 0) t ∧
      (((S4.recordIndex ps (k.e - 1)).val < 16777200 ∧ DetRun o image s 3 t 3 0 ∧ t.pc = pcAt (p + 4)) ∨
       (¬(S4.recordIndex ps (k.e - 1)).val < 16777200 ∧ DetRun o image s 4 t 4 0 ∧ t.pc = pcAt 72086)) := by
  let i := S4.recordIndex ps (k.e - 1)
  have bi : i.val < 16777216 := i.isLt
  obtain ⟨lim, ldSite, mathSite, bltSite, farSite⟩ := rom
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  have ptr := ag .x18 (k.e * 2^3 + indexBase) rfl
  have back : signExtend12 (R4b.imm12 4088) = -(W 8) := by decide
  have adr : s.getReg .x18 + signExtend12 (R4b.imm12 4088) = W (indexBase + 8 * (k.e - 1)) := by
    rw [ptr, back, show k.e * 2^3 + indexBase = indexBase + 8 * (k.e - 1) + 8 by rw [show (2 : Nat)^3 = 8 from rfl]; omega,
      show W (indexBase + 8 * (k.e - 1) + 8) = W (indexBase + 8 * (k.e - 1)) + W 8 from BitVec.ofNat_add .., BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]
  have ld := R4b.justLoad s .x19 .x18 4088 (indexBase + 8 * (k.e - 1)) adr
    ⟨by unfold indexBase; change _ ≤ 68719476736; omega, by unfold indexBase; omega⟩
  rw [mem.index (k.e - 1) (by omega)] at ld
  obtain ⟨r1, pa⟩ := ld.exec p pc (by simp only [List.length_singleton]; omega) (S4.Machine.matchesListed ldSite)
  let a := alu s .x19 (W i.val)
  have agA : Agree (fastLoaded k 0 i.val) a := by
    intro q x e; unfold fastLoaded at e; split at e
    next eq => subst q; cases e; exact aluGet _ _ _ (by decide)
    next ne => exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ e)
  have okS : okList (fastLoaded k 0 i.val) scanMath := by
    simp [scanMath, fastLoaded, okList, Op.ok, Op.inputs, Op.dst]
  obtain ⟨b, r2, pb, mb, rb, keep⟩ := arithRun o (p+1) 1 1 scanMath _ a pa agA okS mathSite
  have base : Agree (fastBaseRegs k 0) b := by
    intro q x e
    have ne : q ≠ .x19 := by rintro rfl; cases e
    refine (keep q (by simp [scanMath, Op.dst, ne])).trans (agA q x ?_)
    simp only [fastLoaded, if_neg ne]; exact e
  have br := branchLT o b (p+2) 72086 (i.val * 2^4) 268435200 .x19 .x4 pb (by omega) bltSite farSite
    (rb .x19 _ rfl) (base .x4 268435200 rfl) (by omega) (by decide)
  simp only [show i.val * 2^4 < 268435200 ↔ i.val < 16777200 by omega] at br
  have all := ((liftRun o r1).trans r2).trans br
  by_cases small : i.val < 16777200
  · simp only [if_pos small] at all
    exact ⟨b.setPC (pcAt (p+4)), mb, fun q x e => base q x e, Or.inl ⟨small, all, rfl⟩⟩
  · simp only [if_neg small] at all
    exact ⟨b.setPC (pcAt 72086), mb, fun q x e => base q x e, Or.inr ⟨small, all, rfl⟩⟩

private theorem raggedSites : Site 72086 [.neg .x18 .x18 8] 1 1 ∧ S4.Machine.conditional .opening 72087 72095 .x18 .x9 true ∧
    ScanRom 72088 ∧ Site 72092 [.hi .x24 72, .neg .x24 .x24 512] 2 2 ∧ S4.Machine.directs .opening 72094 72073 := by decide +kernel

private theorem dropNat (e b : Nat) : (e+1)*2^3+b = e*2^3+b+8 := by omega
private theorem dropOne (v v' : NRegs) (a : Nat) (h : v .x18 = some (a+8)) (h' : v' .x18 = some a) (same : ∀ x, x ≠ .x18 → v' x = v x) :
    okList v [.neg .x18 .x18 8] ∧ Includes v' (finalRegs v [.neg .x18 .x18 8]) := by
  constructor
  · simp [okList, Op.ok, Op.inputs, Op.dst, number, h]
  · intro x n e
    by_cases z : x = .x18
    · subst z; rw [h'] at e; cases e
      simp [finalRegs, Op.put, Op.val, Op.dst, number, h]
    · rw [same x z] at e
      exact (if_neg z).trans e
private theorem dropFacts (n e q : Nat) :
    okList (fastBaseRegs ⟨n,e+1,48,q⟩ 0) [.neg .x18 .x18 8] ∧
    Includes (fastBaseRegs ⟨n,e,48,q⟩ 0) (finalRegs (fastBaseRegs ⟨n,e+1,48,q⟩ 0) [.neg .x18 .x18 8]) :=
  dropOne _ _ (e*2^3+indexBase) (congrArg some (dropNat e indexBase)) rfl
    (fun x z => by cases x <;> first | rfl | exact absurd rfl z)
private theorem moveFacts (n e q : Nat) :
    Includes (fastBaseRegs ⟨n,e,48,294400⟩ 0) (finalRegs (fastBaseRegs ⟨n,e,48,q⟩ 0) [.hi .x24 72, .neg .x24 .x24 512]) := by
  intro x v h; cases x <;> simp [fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at h ⊢ <;> omega
private theorem moveOK (k : Mode) : okList (fastBaseRegs k 0) [.hi .x24 72, .neg .x24 .x24 512] := by
  simp [okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number]

/-- From 72086 with a ragged record at k.e-1: drop records until an interior one, or none, is left. -/
private theorem raggedScan (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (n q : Nat) : ∀ e, 0 < e → e ≤ ps.card →
    ∀ s, Opener.View o td ps C s → Agree (fastBaseRegs ⟨n,e,48,q⟩ 0) s → s.pc = pcAt 72086 →
    (S4.recordIndex ps (e-1)).val ≥ 16777200 →
    ∃ e' t c, e' < e ∧ DetRun o image s c t c 0 ∧ c ≤ 6 * (e - e') + 2 ∧ t.mem = s.mem ∧
      (∀ r, e' ≤ r → r < e → (S4.recordIndex ps r).val ≥ 16777200) ∧
      ((e' = 0 ∧ t.pc = pcAt 72095 ∧ Agree (fastBaseRegs ⟨n,0,48,q⟩ 0) t) ∨
       (0 < e' ∧ (S4.recordIndex ps (e'-1)).val < 16777200 ∧ t.pc = pcAt 72073 ∧ Agree (fastBaseRegs ⟨n,e',48,294400⟩ 0) t)) := by
  intro e
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  obtain ⟨decSite, testSite, scanSite, moveSite, jumpSite⟩ := raggedSites
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro _ be s view ag pc rag
    rw [Nat.add_sub_cancel] at rag
    obtain ⟨okD, incD⟩ := dropFacts n e q
    obtain ⟨a, r1, pa, ma, ra, _⟩ := arithRun o 72086 1 1 _ _ s pc ag okD decSite
    have agA : Agree (fastBaseRegs ⟨n,e,48,q⟩ 0) a := Agree.weaken ra incD
    have ctrl := liftRun o (S4.Machine.branch .opening 72087 72095 .x18 .x9 true testSite a pa)
    have cmp : (a.getReg .x18 == a.getReg .x9) = decide (e = 0) := by
      rw [agA .x18 (e * 2^3 + indexBase) rfl, agA .x9 (indexBase + 8 * 0) rfl,
        S4.Machine.eqNatural _ _ (by unfold indexBase; omega) (by unfold indexBase; omega)]
      exact decide_eq_decide.mpr (by omega)
    rw [cmp] at ctrl
    by_cases z : e = 0
    · subst z
      rw [decide_eq_true rfl] at ctrl
      refine ⟨0, a.setPC (pcAt 72095), 2, by omega, r1.trans ctrl, by omega, ma, ?_, Or.inl ⟨rfl, rfl, fun x v h => agA x v h⟩⟩
      intro r _ hr; rw [show r = 0 by omega]; exact rag
    · rw [decide_eq_false z] at ctrl
      let b := a.setPC (pcAt 72088)
      have vb : Opener.View o td ps C b := (view.same ma).same rfl
      obtain ⟨t, mt, rt, probe⟩ := scanStep o td ps ⟨n,e,48,q⟩ 72088 scanSite (by dsimp; omega) (by dsimp; omega) b C vb (fun x v h => agA x v h) rfl
      dsimp only at probe
      rcases probe with ⟨small, r3, pt⟩ | ⟨small, r3, pt⟩
      · have okM := moveOK ⟨n,e,48,q⟩
        obtain ⟨u, r4, pu, mu, ru, _⟩ := arithRun o 72092 2 2 _ _ t pt rt okM moveSite
        have agU : Agree (fastBaseRegs ⟨n,e,48,294400⟩ 0) u := Agree.weaken ru (moveFacts n e q)
        have r5 := liftRun o (S4.Machine.jump .opening 72094 72073 u pu jumpSite)
        refine ⟨e, u.setPC (pcAt 72073), 8, by omega, (((r1.trans ctrl).trans r3).trans r4).trans r5, by omega,
          mu.trans (mt.trans ma), ?_, Or.inr ⟨by omega, small, rfl, fun x v h => agU x v h⟩⟩
        intro r lo hi; rw [show r = e by omega]; exact rag
      · obtain ⟨e', v, c, lt, run, cost, mv, all, rest⟩ := ih (by omega) (by omega) t (vb.same mt) rt pt (by omega)
        refine ⟨e', v, 6 + c, by omega, ((r1.trans ctrl).trans r3).trans run, by omega, mv.trans (mt.trans ma), ?_, rest⟩
        intro r lo hi
        by_cases top : r = e
        · rw [top]; exact rag
        · exact all r lo (by omega)

private theorem ordered (ps : Positions) (a b : Nat) (ab : a ≤ b) (bb : b < ps.card) :
    (S4.recordIndex ps a).val ≤ (S4.recordIndex ps b).val := by
  have len : (indices ps).length = ps.card := Finset.length_sort ..
  have sorted : (indices ps).Pairwise (·≤·) := Finset.pairwise_sort ..
  have at_ (n : Nat) (h : n < ps.card) : S4.recordIndex ps n = (indices ps)[n]'(by omega) := by
    change (indices ps)[n]?.getD _ = _
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rw [at_ a (by omega), at_ b bb]
  rcases Nat.lt_or_eq_of_le ab with lt | eq
  · exact List.pairwise_iff_getElem.mp sorted a b (by omega) (by omega) lt
  · subst eq; exact le_rfl

/-! ### Entry, both exits and the total -/
def tailOps : List Op := [.hi .x18 409600, .shl .x18 .x18 1, .add .x18 .x8 .x18, .pos .x18 .x18 1024, .hi .x24 393216, .add .x24 .x8 .x24]
private theorem entrySites : Site 72064 [.pos .x6 .x0 128] 1 1 ∧ S4.Machine.conditional .opening 72065 72068 .x16 .x6 true ∧
    Site 72066 [.pos .x3 .x0 3] 1 1 ∧ S4.Machine.directs .opening 72067 71003 ∧ ScanRom 72068 ∧ Site 72072 [.hi .x24 40] 1 1 ∧
    Site 72095 tailOps 6 6 ∧ S4.Machine.directs .opening 72101 72066 := by decide +kernel

/-- Set the divisor of the loop at 71003 and enter it. -/
private theorem enterPlain (o : Oracle) (n r : Nat) (s : MachineState) (pc : s.pc = pcAt 72066) (ag : Agree (fastBaseRegs (started n) r) s) :
    ∃ t, DetRun o image s 2 t 2 0 ∧ t.pc = pcAt 71003 ∧ t.mem = s.mem ∧ Agree (fastBaseRegs (plain n) r) t := by
  obtain ⟨_, _, three, far, _⟩ := entrySites
  obtain ⟨a, r1, pa, ma, ra, _⟩ := arithRun o 72066 1 1 [.pos .x3 .x0 3] _ s pc ag (by simp [fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst]) three
  refine ⟨a.setPC (pcAt 71003), r1.trans (liftRun o (S4.Machine.jump .opening 72067 71003 a pa far)), rfl, ma, ?_⟩
  intro x v h; refine ra x v ?_
  cases x <;> simp [fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at h ⊢ <;> omega

/-- The ragged records left by the lanes. -/
private theorem raggedTail (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (batch : ps.card = 128) (e e' q : Nat) (lt : e < ps.card)
    (rag : ∀ r, e ≤ r → r < ps.card → (S4.recordIndex ps r).val ≥ 16777200) (s : MachineState) (pc : s.pc = pcAt 72095)
    (ag : Agree (fastBaseRegs ⟨ps.card,e',48,q⟩ e) s) (mem : Opener.View o td ps (Opener.seen ((indices ps).take e)) s) :
    ∃ t n c d C, DetRun o image s n t c d ∧ fastBatchCount ((indices ps).take e) + d = RungD.openCalls ps ∧
      n ≤ 154 * 128 + 17 ∧ c ≤ 147 * (128 - e) + 12 ∧ t.pc = pcAt 39455 ∧ Agree (finishRegs ps.card) t ∧
      Opener.View o td ps C t ∧ (∀ h j, Opener.seen (indices ps) h j → C h j) := by
  obtain ⟨_, _, _, _, _, _, tail, far⟩ := entrySites
  have ok : okList (fastBaseRegs ⟨ps.card,e',48,q⟩ e) tailOps := by
    simp [tailOps, fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst, Op.put, Op.val, number]
  obtain ⟨a, r1, pa, ma, ra, _⟩ := arithRun o 72095 6 6 tailOps _ s pc ag ok tail
  let b := a.setPC (pcAt 72066)
  have r2 := liftRun o (S4.Machine.jump .opening 72101 72066 a pa far)
  have agB : Agree (fastBaseRegs (started ps.card) e) b := by
    intro x v h; refine ra x v ?_
    cases x <;> simp [tailOps, fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number, batch, tdAddress, indexBase, rowBase] at h ⊢ <;> omega
  obtain ⟨c, r3, pc3, mc, rc⟩ := enterPlain o ps.card e b rfl agB
  obtain ⟨t, n, cy, d, C, go, count, ns, cs, pt, rt, vt, hs, _⟩ := plainAll o td ps e 147 lt
    (fun r lo hi => by unfold plainCost; rw [if_pos (rag r lo hi)]) c pc3 rc (((mem.same ma).same rfl).same mc)
  have cb := cs batch
  rw [if_pos batch] at pt
  refine ⟨t, 6 + 1 + 2 + n, 6 + 1 + 2 + cy, d, C, ?_, count, by omega, by omega, pt, rt, vt, hs⟩
  simpa only [Nat.zero_add] using ((r1.trans r2).trans r3).trans go

/-- A batch from the scan at 72068 on. -/
private theorem batchRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (batch : ps.card = 128) (s : MachineState) (pc : s.pc = pcAt 72068)
    (ag : Agree (fastBaseRegs (started ps.card) 0) s) (mem : Opener.View o td ps (Opener.seen []) s) :
    ∃ t n c C, DetRun o image s n t c (RungD.openCalls ps) ∧ n ≤ 39975 ∧ c ≤ 289 * 128 + 5 ∧
      t.pc = pcAt 39455 ∧ Agree (finishRegs ps.card) t ∧ Opener.View o td ps C t ∧ (∀ h j, Opener.seen (indices ps) h j → C h j) := by
  obtain ⟨_, _, _, _, scan, exitSite, _, _⟩ := entrySites
  have lenx : (indices ps).length = ps.card := Finset.length_sort ..
  have m0 : Opener.View o td ps (Opener.seen ((indices ps).take 0)) s := mem
  obtain ⟨a, ma, ra, probe⟩ := scanStep o td ps (started ps.card) 72068 scan (by dsimp; omega) le_rfl s _ m0 ag pc
  dsimp only [started] at probe ra
  rcases probe with ⟨small, r1, pa⟩ | ⟨small, r1, pa⟩
  · -- no ragged record: every record runs in a lane
    obtain ⟨b, r2, pb, mb, rb, _⟩ := arithRun o 72072 1 1 [.hi .x24 40] _ a pa ra (by simp [okList, Op.ok, Op.inputs, Op.dst]) exitSite
    have agB : Agree (fastBaseRegs ⟨ps.card,ps.card,48,163840⟩ 0) b := by
      refine Agree.weaken rb ?_
      intro x v h; cases x <;> simp [fastBaseRegs, finalRegs, Op.put, Op.val, Op.dst, number] at h ⊢ <;> omega
    obtain ⟨t, n, go, ns, pt, rt, vt⟩ := tileLoop o td ps ⟨ps.card,ps.card,48,163840⟩ rfl (by dsimp; omega) le_rfl
      (fun r hr => lt_of_le_of_lt (ordered ps r (ps.card - 1) (by dsimp at hr; omega) (by omega)) small) 39455 (by change (W 163840 + signExtend12 2172) &&& ~~~1#64 = pcAt 39455; decide) b pb agB ((m0.same ma).same mb)
    dsimp only at go ns rt vt
    rw [List.take_of_length_le lenx.le, fastCountBatch] at go
    rw [List.take_of_length_le lenx.le] at vt
    refine ⟨t, 3 + 1 + n, 3 + 1 + (289 * ps.card + 1), _, ?_, by omega, by omega, pt, Agree.weaken rt (fastFinish _ _ _ _), vt, fun _ _ p => p⟩
    simpa only [Nat.zero_add] using (r1.trans r2).trans go
  · obtain ⟨e, b, c, lt, r2, cost, mb, rag, rest⟩ := raggedScan o td ps _ ps.card rowBase ps.card (by omega) le_rfl a (m0.same ma) ra pa (by omega)
    have vb := (m0.same ma).same mb
    rcases rest with ⟨z, pb, rb⟩ | ⟨pos, low, pb, rb⟩
    · subst z
      obtain ⟨t, n, cy, d, C, go, count, ns, cs, pt, rt, vt, hs⟩ := raggedTail o td ps batch 0 _ _ lt rag b pb rb vb
      have d0 : d = RungD.openCalls ps := by rw [← count]; simp [fastBatchCount]
      rw [d0] at go
      refine ⟨t, 4 + c + n, 4 + c + cy, C, ?_, by omega, by omega, pt, rt, vt, hs⟩
      simpa only [Nat.zero_add] using (r1.trans r2).trans go
    · obtain ⟨m, k, lanes, ks, pm, rm, vm⟩ := tileLoop o td ps ⟨ps.card,e,48,294400⟩ rfl pos lt.le
        (fun r hr => lt_of_le_of_lt (ordered ps r (e - 1) (by dsimp at hr; omega) (by omega)) low) 72095 (by change (W 294400 + signExtend12 2172) &&& ~~~1#64 = pcAt 72095; decide) b pb rb vb
      dsimp only at lanes ks rm vm
      obtain ⟨t, n, cy, d, C, go, count, ns, cs, pt, rt, vt, hs⟩ := raggedTail o td ps batch e _ _ lt rag m pm rm vm
      refine ⟨t, 4 + c + k + n, 4 + c + (289 * e + 1) + cy, C, ?_, by omega, by omega, pt, rt, vt, hs⟩
      have all := ((r1.trans r2).trans lanes).trans go
      rw [show 0 + 0 + fastBatchCount ((indices ps).take e) + d = RungD.openCalls ps by omega] at all
      exact all

theorem fastLoopRun (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (non : 0 < ps.card) (s : MachineState)
    (pc : s.pc = pcAt 6) (ag : Agree (finalRegs (abi ps.card) initOps) s)
    (mem : Opener.View o td ps (Opener.seen []) s) :
    ∃ t n c C, DetRun o image s n t c (RungD.openCalls ps) ∧
      n ≤ 600 * ps.card + 50 ∧ (ps.card = 128 → c ≤ 289 * ps.card + 30) ∧
      t.pc = pcAt (if ps.card = 128 then 39455 else 37951) ∧ Agree (finishRegs ps.card) t ∧ Opener.View o td ps C t ∧
      (∀ h j, Opener.seen (indices ps) h j → C h j) ∧ (ps.card ≠ 128 → ∀ h j, Opener.full (indices ps) h j → C h j) := by
  have len : ps.card ≤ 16777216 := by change ps.card ≤ LENGTH; simpa using Finset.card_le_univ ps
  obtain ⟨six, test, _, _, _, _, _, _⟩ := entrySites
  obtain ⟨okI, fI⟩ := fastInitOK ps.card
  obtain ⟨a0, ini, pa0, ma, ra, _⟩ := arithRun o 6 22 22 fastInitOps _ s pc ag okI fastInitSite
  have enter := liftRun o (S4.Machine.jump .opening 28 72064 a0 pa0 (by decide))
  let a := a0.setPC (pcAt 72064)
  have agA : Agree (fastBaseRegs (started ps.card) 0) a := fun q x e => Agree.weaken ra fI q x e
  obtain ⟨b, r1, pb, mb, rb, keep⟩ := arithRun o 72064 1 1 [.pos .x6 .x0 128] _ a rfl agA (by simp [fastBaseRegs, okList, Op.ok, Op.inputs, Op.dst]) six
  have agB : Agree (fastBaseRegs (started ps.card) 0) b := by
    intro q x e
    have ne : q ≠ .x6 := by rintro rfl; cases e
    exact (keep q (by simp [Op.dst, ne])).trans (agA q x e)
  have ctrl := liftRun o (S4.Machine.branch .opening 72065 72068 .x16 .x6 true test b pb)
  have cmp : (b.getReg .x16 == b.getReg .x6) = decide (ps.card = 128) := by
    rw [agB .x16 ps.card rfl, rb .x6 128 rfl, S4.Machine.eqNatural _ _ (by omega) (by decide)]
  rw [cmp] at ctrl
  have front := ((ini.trans enter).trans r1).trans ctrl
  have vb : Opener.View o td ps (Opener.seen []) b := ((mem.same ma).same rfl).same mb
  by_cases batch : ps.card = 128
  · rw [decide_eq_true batch] at front
    obtain ⟨t, n, c, C, go, ns, cs, pt, rt, vt, hs⟩ := batchRun o td ps batch (b.setPC (pcAt 72068)) rfl (fun q x e => agB q x e) (vb.same rfl)
    refine ⟨t, 25 + n, 25 + c, C, ?_, by omega, fun _ => by omega, ?_, rt, vt, hs, fun nb => (nb batch).elim⟩
    · simpa only [Nat.zero_add] using front.trans go
    · rw [if_pos batch]; exact pt
  · rw [decide_eq_false batch] at front
    obtain ⟨m, r2, pm, mm, rm⟩ := enterPlain o ps.card 0 (b.setPC (pcAt 72066)) rfl (fun q x e => agB q x e)
    obtain ⟨t, n, c, d, C, go, count, ns, _, pt, rt, vt, hs, hf⟩ := plainAll o td ps 0 293 non
      (fun r _ _ => by unfold plainCost; split <;> omega) m pm rm ((vb.same rfl).same mm)
    have d0 : d = RungD.openCalls ps := by rw [← count]; simp [fastBatchCount]
    rw [d0] at go
    refine ⟨t, 25 + 2 + n, 25 + 2 + c, C, ?_, by omega, fun h => (batch h).elim, pt, rt, vt, hs, hf⟩
    simpa only [Nat.zero_add] using (front.trans r2).trans go
end CommitGolfCandidate.RungD.Opener
