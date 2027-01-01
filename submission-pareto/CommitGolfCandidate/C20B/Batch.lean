import CommitGolfCandidate.C20B.Record

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


structure Batch (td : TD) (b len : Nat) (ns : List Nat) (j : Nat) (xs : List Index)
    (fs : Fields) (s : MachineState) : Prop where
  front : Front td b len 8192 fs ns s
  tag : s.getReg .x5 = 0
  pairs : s.getReg .x28 = 9126805504
  left : s.getReg .x16 = bv (17179869184+8*(j+xs.length))
  ptr : s.getReg .x18 = bv (17179869184+8*j)
  input : Indices s j xs
  consts : Consts s
  block : KeyBlock td s

theorem Batch.pc {td : TD} {b len j : Nat} {ns : List Nat} {xs : List Index} {fs : Fields}
    {s : MachineState} (h : Batch td b len ns j xs fs s) (x : Word) :
    Batch td b len ns j xs fs (s.setPC x) :=
  ⟨h.front.pc x,h.tag,h.pairs,h.left,h.ptr,h.input,h.consts.pc x,h.block⟩

/-- Every record holds 49 full words, so the tail advances the fast cursor by 392. -/
theorem record_words (a : GSparse) (o : Oracle) (i : Index) :
    widths (· / 64) (grecord a o.compression o.permutation i) = 49 := by
  simp only [widths,grecord,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
  decide

theorem batch_step {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) {b len j : Nat} {ns : List Nat} {xs : List Index} {i : Index}
    {fs : Fields} {s : MachineState} (pc : At 2947 s)
    (h : Batch r.2 b len ns j (i::xs) fs s) (lim : j+(i::xs).length ≤ 16777216)
    (cap : ns.length ≤ 256)
    (room : Room b (fs++grecord (gsparse r.2) o.compression o.permutation i)) :
    Reaches o s (fun t => At 3427 t ∧ Batch r.2 b len ns (j+1) xs
      (fs++grecord (gsparse r.2) o.compression o.permutation i) t) := by
  rw [List.length_cons] at lim
  have pre : Incoming i (17179869184+8*j) s :=
    ⟨h.tag,h.front.trap,h.pairs,h.ptr,⟨by omega,by omega⟩,h.input 0 (by simp)⟩
  refine (record_stage ok i _ pc ⟨⟨pre,h.block⟩,h.consts⟩ h.front.stored h.front.stream room).bind ?_
  rintro t ⟨pt,_,fr,st⟩
  have valid : linearOK t moveNext := by
    simp only [moveNext,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  have next : t.getReg .x16 = bv (17179869184+8*(j+1+xs.length)) := by
    rw [fr.rest.x16,h.left,List.length_cons,show j+(xs.length+1) = j+1+xs.length by omega]
  have ptr : t.getReg .x18 + signExtend12 8 = bv (17179869184+8*(j+1)) := by
    rw [fr.rest.x18,h.ptr];exact addr8 j
  have c := st.cursor
  have big : 392 ≤ fastEnd (fs++grecord (gsparse r.2) o.compression o.permutation i) := by
    rw [fastEnd_append,record_words]; exact Nat.le_add_left _ _
  have fast : t.getReg .x15 + signExtend12 392 =
      bv (fastEnd (fs++grecord (gsparse r.2) o.compression o.permutation i)) :=
    (congrArg (· + signExtend12 392) c.fast).trans
      ((add_small _ 392 (by decide)).trans (congrArg bv (Nat.sub_add_cancel big)))
  have tail := h.input.tail.move (by omega) fr.rest.frame
  have kbt : KeyBlock r.2 t := by
    intro q lo hi
    refine Eq.trans (fr.low _ ?_ ?_) (h.block q lo hi)
    all_goals rw [BitVec.toNat_ofNat]; omega
  apply (fixedStraight pt moveNext_code valid).reaches.imp
  rintro _ ⟨pu,rfl⟩
  exact ⟨pu,⟨fr.stored h.front.stored,⟨st.fast,st.slow,st.carry,fast,c.slow,c.used⟩,
    fr.rest.x9.trans h.front.trap,fr.rest.x20.trans h.front.start,fr.rest.x21.trans h.front.last,
    fr.rest.x25.trans h.front.reported,h.front.data.move le_rfl (by omega) fr.mem⟩,
    fr.rest.x5.trans h.tag,fr.rest.x28.trans h.pairs,next,ptr,tail,
    (h.consts.move fr.rest : Consts t),(kbt : KeyBlock r.2 t)⟩

theorem batch_latch (o : Oracle) {td : TD} {b len j : Nat} {ns : List Nat} {xs : List Index}
    {fs : Fields} {s : MachineState} (pc : At 3427 s) (h : Batch td b len ns j xs fs s)
    (lim : j+xs.length ≤ 16777216) :
    Reaches o s (fun t => At (if xs.length=0 then 4863 else 2947) t ∧ Batch td b len ns j xs fs t) := by
  have eq : s.getReg .x18 = s.getReg .x16 ↔ xs.length=0 := by
    rw [h.left,h.ptr]
    constructor
    · intro e; have he := congrArg BitVec.toNat e
      unfold bv at he; rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he; omega
    · intro e; rw [e,Nat.add_zero]
  refine (fixedOrd (i := .BNE .x18 .x16 6272) pc rfl (by simp)
    (t := execInstrBr s (.BNE .x18 .x16 6272)) rfl).reaches.bind ?_
  rintro _ rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases done : xs.length=0
  · simp only [done,not_true_eq_false,↓reduceIte]
    let t := s.setPC (s.pc+4)
    have pt : At 3428 t := pc_next pc (by decide)
    apply (fixedOrd (i := .JAL .x0 5740) pt rfl (by simp)
      (t := execInstrBr t (.JAL .x0 5740)) rfl).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch pt (signExtend21 5740) rfl rfl,(h.pc _).pc _⟩
  · simp only [done,not_false_eq_true,↓reduceIte]
    exact ⟨0,0,0,s.setPC (s.pc+signExtend13 6272),⟨pc_branch pc (signExtend13 6272) rfl (by decide +kernel),h.pc _⟩,
      fun _ => by simp [Execution.charge]⟩

end C20B
