import CommitGolfCandidate.C20B.Select

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

private theorem restore_salt {u : MachineState} {i : Index} {salt : Salt120}
    (ptr : u.getReg .x2 + signExtend12 168 = bv (8589934592+digestAt i))
    (saltIn : SaltAt u salt) : SaltAt (restore u) salt := by
    have lo : 328 ≤ 8589934592 + digestAt i := by omega
    have hi : 8589934592 + digestAt i < 2^64 := by
      have limit : i.val < 16777216 := i.isLt
      unfold digestAt pairAt
      omega
    have far (n : Nat) (small : n < 328) : wordAt (restore u) n = wordAt u n := by
      change (u.setMem (u.getReg .x2 + signExtend12 168) (u.getReg .x7)).getMem (bv n) = _
      rw [ptr, MachineState.getMem_setMem_ne]
      · intro e
        have eq := congrArg BitVec.toNat e
        rw [bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
          Nat.mod_eq_of_lt hi] at eq
        omega
    unfold SaltAt
    rw [far 312 (by decide), far 320 (by decide)]
    exact saltIn

private theorem inverse_tail (o : Oracle) {t : MachineState} {d : TD} {i : Index}
    (pc : At 2944 t) (tag : t.getReg .x5 = 0) (dst : t.getReg .x12 = bv 128)
    (input : oracleInput t = some (.inr (.inr (raw (sparse d) i))))
    (ptr : t.getReg .x2 + signExtend12 168 = bv (8589934592+digestAt i)) :
    FixedCut o t 2 31 1 (fun v => At 2946 v ∧
      SaltAt v (recoverSalt (sparse d) (perm o) i) ∧
      (∀ r, v.getReg r = t.getReg r) ∧
      v = restore (writeBits t (bv 128) (o.permutation.symm (raw (sparse d) i)))) := by
  refine (fixedOracleCall (o := o) pc rfl tag input).bind (m := 1) (d := 1) (r := 0) ?_
  intro u hu
  rw [dst] at hu
  let ans : BitVec 1600 := o.permutation.symm (raw (sparse d) i)
  change u = writeBits t (bv 128) ans at hu
  have regs (r : Reg) : u.getReg r = t.getReg r := by rw [hu]; exact writeBits_register _ _ _ _
  have loc : u.getReg .x2 + signExtend12 168 = bv (8589934592+digestAt i) := by
    rw [regs, ptr]
  have salt : SaltAt u (recoverSalt (sparse d) (perm o) i) := by rw [hu]; exact inverse_salt t o d i
  have pu : At 2945 u := by rw [hu]; exact pc_next pc (by decide)
  have last : ordinaryStep u (.base (.SD .x2 .x7 168)) = some (restore u) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, selected_valid loc, ↓reduceIte, restore]
  apply (fixedOrd (i := .SD .x2 .x7 168) pu rfl (by simp) last).imp
  rintro _ rfl
  refine ⟨pc_next pu (by decide),restore_salt loc salt,?_,congrArg restore hu⟩
  intro r
  rw [← regs]
  cases r <;> rfl

/-- The fixed-oracle execution through the second SD recovers both salt
words and restores the selected pair, including all neighboring words. -/
theorem undo_cut (o : Oracle) {s : MachineState} {d : TD} {i : Index}
    (pc : At 2937 s) (sel : Selected s d i) :
    FixedCut o s 9 38 1 (fun v => At 2946 v ∧
      SaltAt v (recoverSalt (sparse d) (perm o) i) ∧
      (∀ x : Word, 328 ≤ x.toNat → v.mem x = s.mem x) ∧
      ∀ r : Reg, r ∉ [Reg.x3, .x10, .x11, .x12, .x13] → v.getReg r = s.getReg r) := by
  have store : ordinaryStep s (.base (.SD .x2 .x6 168)) = some (unmask s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, selected_valid sel.ptr, ↓reduceIte, unmask]
  let t := seq (unmask s) inverseArgs
  let ans : BitVec 1600 := o.permutation.symm (raw (sparse d) i)
  have next : At 2938 (unmask s) := pc_next pc (by decide)
  have valid : linearOK (unmask s) inverseArgs := by
    simp only [inverseArgs,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  refine (fixedOrd (o := o) (i := .SD .x2 .x6 168) pc rfl (by simp) store).bind (m := 8) (d := 37) (r := 1) ?_
  rintro _ rfl
  refine (fixedStraight next inverseArgs_code valid).bind (m := 2) (d := 31) (r := 1) ?_
  rintro _ ⟨pt,rfl⟩
  apply (inverse_tail o (show At 2944 t from pt) sel.tag rfl (inverse_args sel) sel.ptr).imp
  rintro v ⟨pv,saved,regs,post⟩
  refine ⟨pv,saved,?_,?_⟩
  · rw [post]
    exact restore_frame sel ans
  · intro r hr
    rw [regs]
    cases r <;> first | rfl | simp at hr

/-- The two source reads and inverse are valid for any matching trapdoor.
The frame covers the next index, retained nodes, prior output and all
other groups, even when the next position reuses this very pair. -/
theorem recover_record (o : Oracle) {s : MachineState} {r : Published} {i : Index}
    {m : Message} {salts : CompleteSaltTape120} {idx a b u : Nat}
    (matchesD : Matches o m salts r)
    (pc : At 2923 s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (trap : s.getReg .x9 = 8589934592)
    (pairs : s.getReg .x28 = 9126805504)
    (source : s.getReg .x18 = bv idx) (valid : Readable idx)
    (load : wordAt s idx = bv i.val) (cur : Cursor a b u s) :
    FixedCut o s 23 55 1 (fun v => At 2946 v ∧ SaltAt v (salts i) ∧ Stored r.2 v ∧
      (∀ x : Word, 328 ≤ x.toNat → v.mem x = s.mem x) ∧
      Rest s v ∧ Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧
      v.getReg .x19 = bv i.val ∧ Pair (8589934592+pairAt i) v ∧
      v.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2))) := by
  refine (select_pair o pc stored tag pairs source valid load).bind (m := 9) (d := 38) (r := 1) ?_
  rintro t ⟨pt,sel,index,mem,bud,rg⟩
  apply (undo_cut o pt sel).imp
  rintro v ⟨pv,salt,keep,reg⟩
  have frame (x : Word) (h : 328 ≤ x.toNat) : v.mem x = s.mem x := (keep x h).trans (congrFun mem x)
  have high := stored.frame (fun x lo _ => frame x (by omega))
  have idxreg : v.getReg .x19 = bv i.val := (reg _ (by decide)).trans index
  have lim : i.val < 16777216 := i.isLt
  have num : (v.getReg .x19).toNat < 16777216 := by rw [idxreg,bv,BitVec.toNat_ofNat]; omega
  have z : recoverSalt (sparse r.2) (perm o) i = salts i := read_salt matchesD.2 i
  rw [z] at salt
  refine ⟨pv,salt,high,frame,⟨fun x lo _ => frame x (by omega),?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_⟩,?_,idxreg,⟨⟨?_,?_,?_,num⟩,(reg _ (by decide)).trans sel.pair,
    by unfold pairAt; omega, by unfold pairAt; omega⟩,(reg _ (by decide)).trans bud⟩
  all_goals rw [reg _ (by decide), rg _ (by decide)]
  all_goals first | exact cur.fast | exact cur.slow | exact cur.used | exact tag | exact trap | exact pairs

end C20B
