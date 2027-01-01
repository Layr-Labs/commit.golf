import CommitGolfCandidate.C20B.FrontStep

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


/-- In order, load all remaining halfwords, branch on the real node
number, append the appropriate field and reach the physical flush. -/
theorem front_loopK {o : Oracle} {m : Message} {salts : Key} {R : Published}
    (ok : Matches o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4868 s) (h : FrontK R.2 b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*(ns.length+1) ≤ 8704)
    (bounded : ∀ k ∈ n::ns, 0 < k ∧ k < 1024) (room : Room b (fs ++ (n::ns).map (capField R.2 o))) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b (fs ++ (n::ns).map (capField R.2 o)) ∧
      t.getReg .x25 = bv len) := by
  induction ns generalizing s fs a n with
  | nil =>
    rw [List.map_cons,List.map_nil] at room ⊢
    refine (front_loadK o pc h lo even lim).bind ?_
    rintro v ⟨pv,hv,key,src⟩
    refine (front_routeK ok pv hv (by omega) (by simp at lim ⊢; omega) (bounded n (by simp)).1
      (bounded n (by simp)).2 key src room).bind ?_
    rintro t ⟨pt,ht⟩
    exact front_done o pt ht
  | cons k ks ih =>
    rw [List.length_cons] at lim
    rw [List.map_cons,← List.singleton_append,← List.append_assoc] at room ⊢
    refine (front_loadK o pc h lo even (by simp; omega)).bind ?_
    rintro v ⟨pv,hv,key,src⟩
    refine (front_routeK ok pv hv (by omega) (by simp; omega) (bounded n (by simp)).1
      (bounded n (by simp)).2 key src room.left).bind ?_
    rintro t ⟨pt,ht⟩
    refine (front_again o pt ht (by omega)).bind ?_
    rintro z ⟨pz,hz⟩
    exact ih pz hz (by omega) (by omega) (by omega) (fun j hj => bounded j (by simp at hj ⊢; tauto)) room

theorem front_loop {o : Oracle} {m : Message} {salts : Key} {R : Published}
    (ok : Matches o m salts R) {b len a : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4863 s) (h : Front R.2 b len a fs ns s)
    (mask : s.getReg .x14 = tagMask) (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*ns.length ≤ 8704)
    (bounded : ∀ n ∈ ns, 0 < n ∧ n < 1024) (room : Room b (fs ++ ns.map (capField R.2 o))) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b (fs ++ ns.map (capField R.2 o)) ∧
      t.getReg .x25 = bv len) := by
  cases ns with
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
  | cons n ns =>
    rw [List.length_cons] at lim
    refine (front_enter o pc h mask lo lim).bind ?_
    rintro v ⟨pv,hv⟩
    exact front_loopK ok pv hv lo even lim bounded room

noncomputable def recordsFor (td : TD) (o : Oracle) (p : Positions) : Fields :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap
    (fun i => grecord (gsparse td) o.compression o.permutation i.val)

def AtFront (td : TD) (o : Oracle) (p : Positions) (s : MachineState) : Prop :=
  At 4863 s ∧ Front td (slowBase (fields o td p)) (encodeFields (fields o td p)).length
    8192 (recordsFor td o p) (frontier p) s ∧ Consts s

theorem reference_room {o : Oracle} {m : Message} {s : Key} {r : Published}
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

theorem finish_front {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) {p : Positions} {s : MachineState}
    (pre : AtFront r.2 o p s) : Reaches o s (fun t => ReadyToFlush t (fields o r.2 p)) := by
  obtain ⟨pc,h,consts⟩ := pre
  obtain ⟨room,size⟩ := reference_room ok p
  have f := (actual_caps p).count
  apply (front_loop ok pc h consts.2.1 le_rfl (by decide) (by omega)
    (fun n hn => frontier_range (sortedGroups p) 9 1 le_rfl (by decide) n hn) room).imp
  rintro t ⟨pt,st,len⟩
  refine ⟨pt,st,room.slow,?_⟩
  rw [len,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]

def FrontCut : Prop :=
  ∀ (o : Oracle) (m : Message) (salts : Key) (r : Published),
    Matches o m salts r → ∀ p : Positions, 0 < p.card →
      Reaches o (init r.2 p) (AtFront r.2 o p)

theorem open_meaning_of_front (cut : FrontCut) : C19B.Op.OpenMeaning := by
  apply open_meaning_of_flush
  intro o m salts r ok p pos
  exact (cut o m salts r ok p pos).bind fun _ h => finish_front ok h

end C20B
