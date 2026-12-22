import CommitGolfCandidate.C19B.OpenPair

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Both writes to the selected word are below the indices. The inverse
uses the 200-byte permutation ABI for either member of a pair. -/
theorem store_pair {s : MachineState} {p y n : Nat} {r : Reg}
    (pc : At p s) (op : atWord p = some (.SD .x2 r 168)) (g : Pair y s) (lt : n < 2)
    (ptr : s.getReg .x2 = bv (y+32*n)) :
    Seg s 1 0 (fun v => At (p+1) v ∧ SameRegs s v) := by
  have lim := g.lim; have align := g.al
  have valid := offset8 (i := 168) (x := 168) ptr rfl (by omega) (by omega) (by decide)
  have bound : p < 10819 := by by_contra h;simp [atWord,h] at op
  apply ord pc op (by simp) (t := execInstrBr s (.SD .x2 r 168))
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,valid,↓reduceIte]) rfl (by exact Nat.le_refl 1)
  refine ⟨pc_next pc (by omega),?_,fun i => by cases i <;> rfl⟩
  exact store8 (i := 168) (x := 168) ptr rfl (by omega) (Or.inl (by omega)) (s.getReg r)

theorem pick200 {w : Word} {n : Nat} (h : w = bv n) (lt : n < 2) :
    (0#64 - w) &&& signExtend12 200 = bv (n*200) := by
  subst h; interval_cases n <;> decide

/-- The reply offset `200·n` for `n < 2` is `(−n) & 200`, avoiding the multiplier. -/
def inverseArgs : List Instr := [
  .SUB .x10 .x0 .x1, .ANDI .x10 .x10 200, .ADD .x10 .x26 .x10,
  .ADDI .x11 .x0 200, .ADDI .x12 .x0 128, .ADDI .x13 .x0 2]
theorem inverseArgs_code : covers 2938 inverseArgs = true := by decide +kernel

theorem run_inverse {s : MachineState} {a b u y n : Nat} (pc : At 2938 s)
    (cur : Cursor a b u s) (g : Pair y s) (lt : n < 2)
    (sel : s.getReg .x1 = bv n) (ptr : s.getReg .x2 = bv (y+32*n)) :
    Seg s 36 1 (fun v => At 2945 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x2 = bv (y+32*n) ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s inverseArgs := by
    simp only [inverseArgs,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  let t := seq s inverseArgs
  have ht : Pair y t := ⟨⟨g.idx.tag,g.idx.trap,g.idx.pairs,g.idx.idx⟩,g.base,g.al,g.lim⟩
  have ct : Cursor a b u t := ⟨cur.fast,cur.slow,cur.used⟩
  have rt : Rest s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have src : t.getReg .x10 = bv (y+n*200) := by
    change s.getReg .x26 + ((0#64 - s.getReg .x1) &&& signExtend12 200) = _
    rw [g.base,pick200 sel lt];exact BitVec.ofNat_add_ofNat _ _
  refine (straight pc inverseArgs_code ok).bind (a := 30) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  apply (inverse pt ht.idx.tag src rfl rfl rfl (by have := g.lim;omega) (by have := g.al;omega)).imp
  rintro v ⟨pv,sv⟩
  exact ⟨pv,rt.trans sv.stable.rest,sv.cursor ct,ht.move sv.stable,(sv.reg _).trans ptr,(sv.reg _).trans rfl⟩

theorem recover {s : MachineState} {a b u y n : Nat} (pc : At 2937 s)
    (cur : Cursor a b u s) (g : Pair y s) (lt : n < 2)
    (sel : s.getReg .x1 = bv n) (ptr : s.getReg .x2 = bv (y+32*n)) :
    Seg s 38 1 (fun v => At 2946 v ∧ Rest s v ∧ Cursor a b u v ∧ Pair y v ∧
      v.getReg .x27 = s.getReg .x27) := by
  refine (store_pair (r := .x6) pc rfl g lt ptr).bind (a := 37) (b := 1) ?_
  rintro t ⟨pt,st⟩
  refine (run_inverse pt (st.cursor cur) (g.move st.stable) lt ((st.reg _).trans sel)
    ((st.reg _).trans ptr)).bind (a := 1) (b := 0) ?_
  rintro v ⟨pv,rv,cv,gv,dst,kv⟩
  apply (store_pair (r := .x7) pv rfl gv lt dst).imp
  rintro z ⟨pz,sz⟩
  exact ⟨pz,st.stable.rest.trans (rv.trans sz.stable.rest),sz.cursor cv,gv.move sz.stable,
    (sz.reg _).trans (kv.trans (st.reg _))⟩

end C19B.Op
