import CommitGolfCandidate.C20B.Batch

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem batch_loop {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) {b len j : Nat} {ns : List Nat} {xs : List Index}
    {fs : Fields} {s : MachineState} (pc : At 2893 s)
    (h : Batch r.2 b len ns j xs fs s) (lim : j+xs.length ≤ 16777216) (pos : 0 < xs.length)
    (cap : ns.length ≤ 256)
    (room : Room b (fs++xs.flatMap (record (sparse r.2) o.compression (perm o)))) :
    Reaches o s (fun t => At 4863 t ∧ Front r.2 b len 8192
      (fs++xs.flatMap (record (sparse r.2) o.compression (perm o))) ns t ∧ Consts t) := by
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

def AtScan (td : TD) (p : Positions) (s : MachineState) : Prop :=
  At 4374 s ∧ Scan p.card (sortedGroups p) (frontier p).length (leaves16 (frontier p)) s ∧
  Stored td s ∧ Indices s 0 (order p) ∧ Queue s 8192 (frontier p)

theorem finish_scan {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) {p : Positions} (pos : 0 < p.card) {s : MachineState}
    (start : AtScan r.2 p s) : Reaches o s (AtFront r.2 o p) := by
  obtain ⟨pc,scan,stored,idx,data⟩ := start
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
  have start : Batch r.2 (slowBase (fields o r.2 p)) (encodeFields (fields o r.2 p)).length
      (frontier p) 0 (order p) [] (seq v loopSetup) :=
    ⟨⟨stored.frame (fun x _ _ => congrFun mem x),
      ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩,live.trap,live.begin,live.endPtr,len,
      data.move le_rfl (by omega) (fun x _ _ => congrFun mem x)⟩,live.tag,live.pairs,last,live.index,
      idx.move (by omega) (fun x _ _ => congrFun mem x),loopSetup_consts live.trap live.pairs⟩
  refine (fixedOrd (i := .JAL .x0 2091084) pu (by decide +kernel) (by simp)
    (t := execInstrBr (seq v loopSetup) (.JAL .x0 2091084)) rfl).reaches.bind ?_
  rintro _ rfl
  have pj : At 2893 (execInstrBr (seq v loopSetup) (.JAL .x0 2091084)) :=
    pc_branch pu (signExtend21 2091084) rfl (by decide +kernel)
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
