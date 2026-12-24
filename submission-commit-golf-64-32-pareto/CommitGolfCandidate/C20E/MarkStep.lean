import CommitGolfCandidate.C20E.Bump
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks high walk bump load)
set_option maxHeartbeats 1100000

theorem ix_high {s : MachineState} {x : CheckInput} (h : high (checkStart x) s)
    (j : Nat) (hj : j < x.positions.card) :
    s.getMem (bv (ix j)) = bv ((ordered x.positions)[j]'(by simpa [ordered] using hj)).val.val := by
  have bound := card_bound x.positions
  have e : s.getMem (bv (ix j)) = (checkStart x).getMem (bv (ix j)) :=
    h _ (by rw [bv_toNat (by unfold ix;omega)];unfold ix;omega)
  rw [e];exact ix_word x j (List.getElem?_eq_getElem _)

theorem mark_back (o : Oracle) {s : MachineState} {n : Nat} (pc : At 37 s)
    (r2 : s.getReg .x2 = bv n) (lim : n ≤ 16777216) :
    ∃ w, Reach o s (s.setPC w) [] ∧ At (if n=0 then 38 else 13) (s.setPC w) := by
  have e : s.getReg .x2 = s.getReg .x0 ↔ n=0 := by
    rw [r2];exact bv_inj (by omega) (by decide : 0 < W64)
  have r := one_step (o := o) (i := .BNE .x2 .x0 8096) pc rfl (by simp) rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,e] at r
  by_cases hn : n=0
  · simp only [hn,not_true_eq_false,↓reduceIte] at r ⊢
    exact ⟨_,r,at_step pc (by decide)⟩
  · simp only [hn,not_false_eq_true,↓reduceIte] at r ⊢
    exact ⟨_,r,C19B.pc_branch pc (signExtend13 8096) rfl rfl⟩

theorem first_next {p : Positions} {j : Nat} (hj : j < (ordered p).length) (d n : Nat) :
    capIsMarked (c4Group (ordered p)[j].val :: firstGroups p j) n d =
      capIsMarked (firstGroups p (j+1)) n d := by
  unfold firstGroups
  rw [List.take_succ_eq_append_getElem hj,List.map_append]
  simp only [List.map_cons,List.map_nil,Function.comp_apply,capIsMarked,List.any_append,
    List.any_cons,List.any_nil,Bool.or_false]
  exact Bool.or_comm _ _

theorem walk_result (o : Oracle) {s : MachineState} {g : Nat} (pc : At 16 s)
    (reg : C19B.regs s .x4 = g) (lt : g < 1024) (one : s.getReg .x3 = 1)
    (e : EmptyFlags s) :
    ∃ t, Reach o s t [] ∧ At 35 t ∧ EmptyFlags t ∧ C19B.Op.doneWalk s 9 g t := by
  have eff := C19B.Op.walk_effect 9 s g lt reg one
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 16 (walk 9) = true by decide +kernel) (linear eff.1)
  exact ⟨_,r,a,walk_empty 9 s (by omega) e,eff.2⟩


theorem load_one (o : Oracle) {s : MachineState} {j : Nat} {i : Index}
    (pc : At 13 s) (lt : j < 16777216) (x1 : s.getReg .x1 = bv (ix j))
    (idx : s.getMem (bv (ix j)) = bv i.val) :
    ∃ u, Reach o s u [] ∧ At 16 u ∧ C19B.regs u .x4 = c4Group i ∧
      (∀ q, q ≠ .x4 → u.getReg q = s.getReg q) ∧ u.mem = s.mem := by
  have al : ix j%8=0 := by unfold ix;omega
  have hi : ix j+8 ≤ 68719476736 := by unfold ix;omega
  have ok : linearOK s load := by sym [load,x1]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 13 load = true by decide +kernel) ok
  let u := seq s load
  have il : i.val < 16777216 := i.isLt
  have num : C19B.regs u .x4 = c4Group i := by
    rw [c4_val]
    simp only [C19B.regs,u,seq,load,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),x1,show signExtend12 0=0#64 by decide,
      BitVec.add_zero,idx,BitVec.toNat_add,BitVec.toNat_ushiftRight,
      show (15 : BitVec 6).toNat = 15 by decide,show (signExtend12 512).toNat = 512 by decide,
      Nat.shiftRight_eq_div_pow,bv,BitVec.toNat_ofNat,two64]
    omega
  refine ⟨_,r,a,num,?_,rfl⟩
  intro q n
  have n' := Ne.symm n
  sym [load,n,n']

theorem mark_finish (o : Oracle) {x : CheckInput} {s v : MachineState} {j : Nat}
    (h : Marking x j s) (lt : j < x.positions.card)
    (av' : At 35 v) (marks : Marks v (firstGroups x.positions (j+1)))
    (save : ∀ q, q ≠ .x4 → v.getReg q = s.getReg q)
    (empty : EmptyFlags v) (mem : high (checkStart x) v) :
    ∃ t, Reach o v t [] ∧ Marking x (j+1) t := by
  have lim := card_bound x.positions
  obtain ⟨y,rv,av,reg1,reg2,G,m⟩ := bump_run o av'
    ((save .x1 (by decide)).trans h.x1) ((save .x2 (by decide)).trans h.x2) (by omega)
  rw [show ix j+8=ix (j+1) by unfold ix;omega] at reg1
  rw [show x.positions.card-j-1=x.positions.card-(j+1) by omega] at reg2
  have keep (q : Reg) (n1 : q ≠ .x1) (n2 : q ≠ .x2) (n4 : q ≠ .x4) :
      y.getReg q = s.getReg q := (G q n1 n2).trans (save q n4)
  have byte (a : Word) : y.getByte a=v.getByte a := by
    unfold MachineState.getByte MachineState.getMem;rw [m]
  obtain ⟨w,rw',aw⟩ := mark_back o (show At 37 y from av) reg2 (by omega)
  have eq : (if x.positions.card-(j+1)=0 then 38 else 13) =
      (if j+1=x.positions.card then 38 else 13) := by split_ifs <;> omega
  rw [eq] at aw
  refine ⟨_,rv.trans rw',aw,?_,?_,?_,?_,?_,?_,?_,reg1,reg2,?_,?_,?_,?_⟩
  · exact (keep .x8 (by decide) (by decide) (by decide)).trans h.x8
  · exact (keep .x9 (by decide) (by decide) (by decide)).trans h.x9
  · exact (keep .x14 (by decide) (by decide) (by decide)).trans h.x14
  · exact (keep .x15 (by decide) (by decide) (by decide)).trans h.x15
  · exact (keep .x16 (by decide) (by decide) (by decide)).trans h.x16
  · exact (keep .x17 (by decide) (by decide) (by decide)).trans h.x17
  · exact (keep .x18 (by decide) (by decide) (by decide)).trans h.x18
  · exact (keep .x3 (by decide) (by decide) (by decide)).trans h.x3
  · exact fun d n hd b => (byte _).trans (marks _ _ hd b)
  · exact fun n hn => (byte _).trans (empty _ hn)
  · exact fun z hz => (congrFun m z).trans (mem z hz)


theorem mark_step (o : Oracle) {x : CheckInput} {s : MachineState} {j : Nat}
    (h : Marking x j s) (lt : j < x.positions.card) :
    ∃ t, Reach o s t [] ∧ Marking x (j+1) t := by
  have lim := card_bound x.positions
  have pc : At 13 s := by simpa [lt.ne] using h.pc
  have hj : j < (ordered x.positions).length := by simpa [ordered] using lt
  let i := ((ordered x.positions)[j]'hj).val
  have idx : s.getMem (bv (ix j)) = bv i.val := ix_high h.mem j lt
  obtain ⟨u,r,a,num,G,M⟩ := load_one o pc (by omega) h.x1 idx
  have il : i.val < 16777216 := i.isLt
  have b : 512 ≤ c4Group i ∧ c4Group i < 1024 := by rw [c4_val];omega
  have bytes (a : Word) : u.getByte a = s.getByte a := by
    unfold MachineState.getByte MachineState.getMem;rw [M]
  have emp : EmptyFlags u := fun n hn => (bytes _).trans (h.empty _ hn)
  have flags : Marks u (firstGroups x.positions j) := fun d n hd hn =>
    (bytes _).trans (h.marks d n hd hn)
  obtain ⟨v,ru,av,empty,post⟩ := walk_result o a num b.2 ((G _ (by decide)).trans h.x3) emp
  have marks : Marks v (firstGroups x.positions (j+1)) := by
    have m := C19B.Op.insert_group b.1 b.2 flags post
    intro d n hd l
    exact (m d n hd l).trans (congrArg C19B.Op.lit (first_next hj d n))
  have mem : high (checkStart x) v := C20B.high_trans h.mem
    (C20B.high_trans (show high s u from fun z _ => congrFun M z) post.2.1)
  obtain ⟨t,rt,e⟩ := mark_finish o h lt av marks
    (fun q hq => (post.1 q hq).trans (G q hq)) empty mem
  exact ⟨_,(r.trans ru).trans rt,e⟩

end C20E
