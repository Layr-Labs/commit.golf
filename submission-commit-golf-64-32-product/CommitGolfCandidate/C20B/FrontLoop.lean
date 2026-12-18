import CommitGolfCandidate.C20B.FrontStep

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- In order, load all remaining halfwords, branch on the real node
number, append the appropriate field and reach the physical flush. -/
theorem front_loop (o : Oracle) {td : TD} {b len a : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4863 s) (h : Front td b len a fs ns s)
    (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*ns.length ≤ 8448)
    (bounded : ∀ n ∈ ns, n < 512) (room : Room b (fs ++ ns.map (capField td o))) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b (fs ++ ns.map (capField td o)) ∧
      t.getReg .x25 = bv len) := by
  induction ns generalizing s fs a with
  | nil =>
    have eq : s.getReg .x20 = s.getReg .x21 := h.start.trans h.last.symm
    let u := s.setPC (s.pc + signExtend13 204)
    have step : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BEQ .x20 .x21 204) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,eq,beq_self_eq_true,↓reduceIte,u])
    apply step.reaches.imp
    rintro _ rfl
    rw [List.map_nil,List.append_nil]
    exact ⟨pc_branch pc (signExtend13 204) rfl rfl,(h.pc _).stream,h.reported⟩
  | cons n ns ih =>
    rw [List.length_cons] at lim
    rw [List.map_cons,← List.singleton_append,← List.append_assoc] at room ⊢
    refine (front_load o pc h even lo lim).bind ?_
    rintro v ⟨pv,hv,key,threshold,src⟩
    refine (front_route o pv hv lo lim (bounded n (by simp)) key threshold src room.left).bind ?_
    rintro t ⟨pt,ht⟩
    refine (front_next o pt ht lo lim).bind ?_
    rintro z ⟨pz,hz⟩
    exact ih pz hz (by omega) (by omega) (by omega) (fun k hk => bounded k (by simp [hk])) room

def recordsFor (td : TD) (o : Oracle) (p : Positions) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun i => record (sparse td) o.compression (perm o) i.val)

def AtFront (td : TD) (o : Oracle) (p : Positions) (s : MachineState) : Prop :=
  At 4863 s ∧ Front td (slowBase (fields o td p)) (encodeFields (fields o td p)).length
    8192 (recordsFor td o p) (frontier p) s

theorem reference_room {o : Oracle} {m : Message} {s : CompleteSaltTape} {r : Published}
    (ok : Matches o m s r) (p : Positions) :
    Room (slowBase (fields o r.2 p)) (fields o r.2 p) ∧
      (encodeFields (fields o r.2 p)).length < 2^64 := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  obtain ⟨f,_,_⟩ := actual_caps p
  obtain ⟨base,slow,len⟩ := fields_layout ok p
  refine ⟨⟨(fast_cursor _).le,?_,?_⟩,?_⟩
  · rw [base];unfold origin;omega
  · rw [slowEnd,cursorAt,base,slow]; unfold origin CommitGolf.C18.tailBits;omega
  · rw [len]; unfold CommitGolf.C18.wire CommitGolf.C18.tailBits;omega

theorem finish_front {o : Oracle} {m : Message} {salts : CompleteSaltTape} {r : Published}
    (ok : Matches o m salts r) {p : Positions} {s : MachineState}
    (pre : AtFront r.2 o p s) : Reaches o s (fun t => ReadyToFlush t (fields o r.2 p)) := by
  obtain ⟨pc,h⟩ := pre
  obtain ⟨room,size⟩ := reference_room ok p
  have f := (actual_caps p).count
  apply (front_loop o pc h le_rfl (by decide) (by omega)
    (fun n hn => (frontier_range (sortedGroups p) 8 1 le_rfl (by decide) n hn).2) room).imp
  rintro t ⟨pt,st,len⟩
  refine ⟨pt,st,room.slow,?_⟩
  rw [len,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]

def FrontCut : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : CompleteSaltTape) (r : Published),
    Matches o m salts r → ∀ p : Positions, 0 < p.card →
      Reaches o (init r.2 p) (AtFront r.2 o p)

theorem open_meaning_of_front (cut : FrontCut) : C19B.Op.OpenMeaning := by
  apply open_meaning_of_flush
  intro o m salts r ok p pos
  exact (cut o m salts r ok p pos).bind fun _ h => finish_front ok h

end C20B
