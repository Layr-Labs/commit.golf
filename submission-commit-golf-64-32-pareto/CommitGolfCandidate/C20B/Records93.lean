import CommitGolfCandidate.C20B.Batch
import CommitGolfCandidate.C20B.Writer93

/-! P93 record loop (4396 → 4863), value level: loop setup, jump to 2939, one `record_stage93`
per sorted position. Leaves the writer entry `AtFront93`. The two layout identities
(`gOrg = slowBase fields93`, `gLen = |encodeFields fields93|`) are pure arithmetic hypotheses here. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 P93.Open
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem batch_loop93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) {b len j : Nat} {ns : List Nat} {xs : List Index}
    {fs : Fields} {s : MachineState} (pc : At 2939 s)
    (h : Batch r.2 b len ns j xs fs s) (lim : j+xs.length ≤ 16777216) (pos : 0 < xs.length)
    (cap : ns.length ≤ 256)
    (room : Room b (fs++xs.flatMap (GradedParent.P93.record93 (sparse r.2) o.compression (perm o)))) :
    Reaches o s (fun t => At 4863 t ∧ Front r.2 b len 8192
      (fs++xs.flatMap (GradedParent.P93.record93 (sparse r.2) o.compression (perm o))) ns t ∧ Consts t) := by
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

theorem records93_order (td : TD) (o : Oracle) (p : Positions) :
    records93 o td p = (order p).flatMap (GradedParent.P93.record93 (sparse td) o.compression (perm o)) := by
  rw [← attached_order,List.flatMap_map]; rfl

theorem nF93_le (p : Positions) (pos : 0 < p.card) : nF93 p ≤ 256 := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have card : (order p).length = p.card := by simp [order]
  have glen : (sortedGroups p).length ≤ p.card := by rw [groups_order, List.length_map, card]
  have gne : sortedGroups p ≠ [] := by
    intro e
    have l : (sortedGroups p).length = p.card := by rw [groups_order, List.length_map, card]
    rw [e] at l; simp at l; omega
  have range : ∀ g ∈ sortedGroups p, 512 ≤ g ∧ g < 1024 := by
    intro g hg
    rw [groups_order] at hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact group_bounds i
  have bits := frontier_bits93 (counts_of (sortedGroups p) p.card glen gne range)
  unfold nF93; omega

/-- **The record loop, from the live state, assuming the two layout identities.** -/
theorem records_from_live {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) {p : Positions} (pos : 0 < p.card) {s : MachineState}
    (start : AtLive93 r.2 p s)
    (org : gOrg p.card (nF93 p) (nA93 p) = slowBase (fields93 o r.2 p))
    (lenE : gLen p.card (nF93 p) (nA93 p) (nL93 p) = (encodeFields (fields93 o r.2 p)).length) :
    Reaches o s (AtFront93 r.2 o p) := by
  obtain ⟨pv,live,data,flen,stored,idx,z24⟩ := start
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have card : (order p).length = p.card := by simp [order]
  have cnt := nF93_le p pos
  have cap : (GradedParent.P93.capFrontier655 (sortedGroups p)).length ≤ 256 := by omega
  obtain ⟨rm0,size⟩ := room93 o r.2 p cap
  have rm : Room (slowBase (fields93 o r.2 p)) ((order p).flatMap
      (GradedParent.P93.record93 (sparse r.2) o.compression (perm o)) ++
      (GradedParent.P93.capFrontier655 (sortedGroups p)).map (capField93 r.2 o)) := by
    have e := records93_order r.2 o p
    unfold fields93 at rm0
    exact e ▸ rm0
  have stream : Streams s (slowBase (fields93 o r.2 p)) [] := by
    rw [← org]
    constructor
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    · intro i _
      rw [z24]
      simp [remainder, slowBits]
      all_goals rfl
    · exact ⟨live.fast,live.slow,live.bit⟩
  have valid : linearOK s loopSetup := by
    simp only [loopSetup,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  refine (fixedStraight pv loopSetup_code valid).reaches.bind ?_
  rintro _ ⟨pu,rfl⟩
  have c := stream.cursor
  have last : (seq s loopSetup).getReg .x16 = bv (17179869184+8*(0+(order p).length)) := by
    change (s.getReg .x16 <<< (3 : Nat)) + s.getReg .x18 = _
    rw [live.left,live.index,Nat.zero_add,card]; exact endIndex_value p.card
  have len : (seq s loopSetup).getReg .x25 = bv (encodeFields (fields93 o r.2 p)).length := by
    change s.getReg .x25 = _
    rw [live.len, lenE]
  have endp : (seq s loopSetup).getReg .x21 =
      bv (8192+2*(GradedParent.P93.capFrontier655 (sortedGroups p)).length) := by
    change s.getReg .x21 = _
    rw [live.endPtr, flen]
  have bstart : Batch r.2 (slowBase (fields93 o r.2 p)) (encodeFields (fields93 o r.2 p)).length
      (GradedParent.P93.capFrontier655 (sortedGroups p)) 0 (order p) [] (seq s loopSetup) :=
    ⟨⟨stored,⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩,live.trap,live.begin,endp,len,
      data.move le_rfl (by omega) (fun _ _ _ => rfl)⟩,live.tag,live.pairs,last,live.index,
      idx.move (by omega) (fun _ _ _ => rfl),loopSetup_consts live.trap live.pairs⟩
  refine (fixedOrd (i := .JAL .x0 2091268) pu (by decide +kernel) (by simp)
    (t := execInstrBr (seq s loopSetup) (.JAL .x0 2091268)) rfl).reaches.bind ?_
  rintro _ rfl
  have pj : At 2939 (execInstrBr (seq s loopSetup) (.JAL .x0 2091268)) :=
    pc_branch pu (signExtend21 2091268) rfl (by decide +kernel)
  have hb := batch_loop93 ok pj (bstart.pc _) (by omega) (by omega) cap
    (by rw [List.nil_append]; exact rm.left)
  rw [List.nil_append] at hb
  apply hb.imp
  rintro t ⟨pt,ft,kt⟩
  exact ⟨pt,(records93_order r.2 o p) ▸ ft,kt.2.1,cap⟩

end C20B
