import CommitGolfCandidate.C20B.Batch

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem batch_loop {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) {b len j : Nat} {ns : List Nat} {xs : List Index}
    {fs : Fields} {s : MachineState} (pc : At 2947 s)
    (h : Batch r.2 b len ns j xs fs s) (lim : j+xs.length ≤ 16777216) (pos : 0 < xs.length)
    (cap : ns.length ≤ 256)
    (room : Room b (fs++xs.flatMap (grecord (gsparse r.2) o.compression o.permutation))) :
    Reaches o s (fun t => At 4863 t ∧ Front r.2 b len 8192
      (fs++xs.flatMap (grecord (gsparse r.2) o.compression o.permutation)) ns t ∧ Consts t) := by
  induction xs generalizing j s fs with
  | nil => simp at pos
  | cons i xs ih =>
    rw [List.flatMap_cons,← List.append_assoc] at room ⊢
    refine (batch_step ok pc h lim cap room.left).bind ?_
    rintro v ⟨pv,hv⟩
    rw [List.length_cons] at lim
    refine (batch_latch o pv hv (by omega)).bind ?_
    rintro t ⟨pt,ht⟩
    by_cases e : xs.length=0
    · rw [ite_eq_left e] at pt
      have eq := List.eq_nil_of_length_eq_zero e
      subst xs
      rw [List.flatMap_nil,List.append_nil]
      exact ⟨0,0,0,t,⟨pt,ht.front,ht.consts⟩,fun _ => by simp [Execution.charge]⟩
    rw [ite_eq_right e] at pt
    exact ih pt ht (by omega) (by omega) room

theorem keyCopy_ok {s : MachineState} (h6 : s.getReg .x6 = 9932111872#64) : linearOK s keyCopy := by
  have l8 : accessValid (9932111872#64 + signExtend12 8) 8 = true := by decide
  have l16 : accessValid (9932111872#64 + signExtend12 16) 8 = true := by decide
  have l24 : accessValid (9932111872#64 + signExtend12 24) 8 = true := by decide
  have w0 : accessValid (0#64 + signExtend12 344) 8 = true := by decide
  have w8 : accessValid (0#64 + signExtend12 352) 8 = true := by decide
  have w16 : accessValid (0#64 + signExtend12 360) 8 = true := by decide
  simp (disch := decide) only [keyCopy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,x0zero,h6,l8,l16,l24,w0,w8,w16,↓reduceIte]
  simp

/-- The key copy writes only the words at 344, 352 and 360. -/
theorem keyCopy_mem (s : MachineState) (q : Word) (lo : 368 ≤ q.toNat) :
    (seq s keyCopy).mem q = s.mem q := by
  have n0 : q ≠ 0#64 + signExtend12 344 := by intro e; rw [e] at lo; revert lo; decide
  have n8 : q ≠ 0#64 + signExtend12 352 := by intro e; rw [e] at lo; revert lo; decide
  have n16 : q ≠ 0#64 + signExtend12 360 := by intro e; rw [e] at lo; revert lo; decide
  simp (disch := decide) only [seq,keyCopy,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
    MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,
    x0zero]
  simp only [memPC,memReg,memFar _ _ n0,memFar _ _ n8,memFar _ _ n16]

theorem keyCopy_reg (s : MachineState) (r : Reg) (hr : r ≠ .x1) :
    (seq s keyCopy).getReg r = s.getReg r := by
  simp only [seq,keyCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,getReg_setMem,MachineState.getReg_setReg_ne _ _ _ _ hr.symm]

theorem keyCopy_words (s : MachineState) (h6 : s.getReg .x6 = 9932111872#64) (m : Nat) (hm : m < 3) :
    wordAt (seq s keyCopy) (344+8*m) = wordAt s (9932111880+8*m) := by
  have a0 : s.getReg .x0 + signExtend12 344 = BitVec.ofNat 64 344 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have a1 : s.getReg .x0 + signExtend12 352 = BitVec.ofNat 64 352 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have a2 : s.getReg .x0 + signExtend12 360 = BitVec.ofNat 64 360 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  have b0 : (9932111872#64) + signExtend12 8 = BitVec.ofNat 64 9932111880 := by decide
  have b1 : (9932111872#64) + signExtend12 16 = BitVec.ofNat 64 9932111888 := by decide
  have b2 : (9932111872#64) + signExtend12 24 = BitVec.ofNat 64 9932111896 := by decide
  have n01 : BitVec.ofNat 64 344 ≠ BitVec.ofNat 64 352 := by decide
  have n02 : BitVec.ofNat 64 344 ≠ BitVec.ofNat 64 360 := by decide
  have n12 : BitVec.ofNat 64 352 ≠ BitVec.ofNat 64 360 := by decide
  have m1 : BitVec.ofNat 64 9932111888 ≠ BitVec.ofNat 64 344 := by decide
  have m2 : BitVec.ofNat 64 9932111896 ≠ BitVec.ofNat 64 344 := by decide
  have m3 : BitVec.ofNat 64 9932111896 ≠ BitVec.ofNat 64 352 := by decide
  interval_cases m
  all_goals
    simp (disch := decide) only [wordAt,seq,keyCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,
      MachineState.getMem_setPC,MachineState.getMem_setReg,h6,a0,a1,a2,b0,b1,b2,
      MachineState.getMem_setMem_eq,MachineState.getMem_setMem_ne n01,MachineState.getMem_setMem_ne n02,
      MachineState.getMem_setMem_ne n12,MachineState.getMem_setMem_ne n01.symm,
      MachineState.getMem_setMem_ne n02.symm,MachineState.getMem_setMem_ne n12.symm,
      MachineState.getMem_setMem_ne m1,MachineState.getMem_setMem_ne m2,MachineState.getMem_setMem_ne m3,
      Nat.mul_zero,Nat.add_zero]
    try rfl

def AtScan (td : TD) (p : Positions) (s : MachineState) : Prop :=
  At 4374 s ∧ Scan p.card (sortedGroups p) (frontier p).length (leaves16 (frontier p)) s ∧
  Stored td s ∧ Indices s 0 (order p) ∧ Queue s 8192 (frontier p) ∧ LowZero s

theorem finish_scan {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) {p : Positions} (pos : 0 < p.card) {s : MachineState}
    (start : AtScan r.2 p s) : Reaches o s (AtFront r.2 o p) := by
  obtain ⟨pc,scan,stored,idx,data,lz⟩ := start
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have cap := (actual_caps p).count
  have card : (order p).length = p.card := by simp [order]
  refine (layout_cut o ok pc scan).reaches.bind ?_
  rintro v ⟨pv,mem,live,stream,len⟩
  have rm : Room (slowBase (fields o r.2 p)) (recordsFor r.2 o p ++
      (frontier p).map (capField r.2 o)) := (reference_room ok p).1
  rw [records_order r.2 o p] at rm
  have valid : linearOK v loopSetup := by
    simp only [loopSetup,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  refine (fixedStraight pv loopSetup_code valid).reaches.bind ?_
  rintro _ ⟨pu,rfl⟩
  have c := stream.cursor
  have last : (seq v loopSetup).getReg .x16 = bv (17179869184+8*(0+(order p).length)) := by
    change (v.getReg .x16 <<< (3 : Nat)) + v.getReg .x18 = _
    rw [live.left,live.index,Nat.zero_add,card]; exact endIndex_value p.card
  obtain ⟨kt,h6⟩ := loopSetup_consts (s := v) live.trap
  have valid2 : linearOK (seq v loopSetup) keyCopy := keyCopy_ok h6
  refine (fixedStraight pu keyCopy_code valid2).reaches.bind ?_
  rintro _ ⟨pk,rfl⟩
  let w := seq (seq v loopSetup) keyCopy
  have rg : ∀ r : Reg, r ≠ .x1 → w.getReg r = (seq v loopSetup).getReg r :=
    fun r hr => keyCopy_reg _ r hr
  have wm : ∀ q : Word, 368 ≤ q.toNat → w.mem q = s.mem q :=
    fun q lo => (keyCopy_mem _ q lo).trans (congrFun mem q)
  have room0 : Room (slowBase (fields o r.2 p)) [] :=
    (show Room _ ([] ++ (order p).flatMap (grecord (gsparse r.2) o.compression o.permutation)) from
      by rw [List.nil_append]; exact rm.left).left
  have st0 : Streams (seq v loopSetup) (slowBase (fields o r.2 p)) [] :=
    ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  have stw : Streams w (slowBase (fields o r.2 p)) [] :=
    st0.move room0 (fun x lo => keyCopy_mem _ x (by unfold proofBase at lo; omega))
      ⟨(rg .x15 (by decide)).trans c.fast,(rg .x22 (by decide)).trans c.slow,
        (rg .x23 (by decide)).trans c.used⟩ (rg .x24 (by decide))
  have kw : Consts w := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [rg _ (by decide)]
    exacts [kt.1,kt.2.1,kt.2.2.1,kt.2.2.2.1,kt.2.2.2.2.1,kt.2.2.2.2.2]
  have start : Batch r.2 (slowBase (fields o r.2 p)) (encodeFields (fields o r.2 p)).length
      (frontier p) 0 (order p) [] w :=
    ⟨⟨stored.frame (fun x lo _ => wm x (by omega)),stw,
      (rg .x9 (by decide)).trans live.trap,(rg .x20 (by decide)).trans live.begin,
      (rg .x21 (by decide)).trans live.endPtr,(rg .x25 (by decide)).trans len,
      data.move le_rfl (by omega) (fun x lo _ => wm x (by omega))⟩,
      (rg .x5 (by decide)).trans live.tag,(rg .x28 (by decide)).trans live.pairs,
      (rg .x16 (by decide)).trans last,(rg .x18 (by decide)).trans live.index,
      idx.move (by omega) (fun x lo _ => wm x (by omega)),kw,?_⟩
  swap
  · intro j lo hi
    by_cases big : 4 ≤ j
    · rw [block_zero _ j big]
      exact (wm _ (by rw [BitVec.toNat_ofNat]; omega)).trans (lz j big hi)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m+1 := ⟨j-1, by omega⟩
      have sk := (stored.frame (t := seq v loopSetup) (fun x _ _ => congrFun mem x)).key
      have rw' := read_buffer_word (seq v loopSetup) (8589934592+keyOffset) 24 m
        (by unfold keyOffset; omega) (by omega)
      rw [show 336+8*(m+1) = 344+8*m by omega, keyCopy_words _ h6 m (by omega), block_key _ m (by omega)]
      rw [sk] at rw'
      rw [rw']
      unfold keyOffset; rfl
  refine (fixedOrd (i := .JAL .x0 2091284) pk (by decide +kernel) (by simp)
    (t := execInstrBr w (.JAL .x0 2091284)) rfl).reaches.bind ?_
  rintro _ rfl
  have pj : At 2947 (execInstrBr w (.JAL .x0 2091284)) :=
    pc_branch pk (signExtend21 2091284) rfl (by decide +kernel)
  have h := batch_loop ok pj (start.pc _) (by omega) (by omega) cap (by rw [List.nil_append];exact rm.left)
  rw [List.nil_append,← records_order r.2 o p] at h
  exact h

def ScanCut : Prop :=
  ∀ (o : Oracle) (td : TD) (p : Positions), 0 < p.card →
    Reaches o (init td p) (AtScan td p)

theorem open_meaning_of_scan (cut : ScanCut) : C19B.Op.OpenMeaning := by
  apply open_meaning_of_front
  intro o m salts r ok p pos
  exact (cut o r.2 p pos).bind fun _ h => finish_scan ok pos h
end C20B
