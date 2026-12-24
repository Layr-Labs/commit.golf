import CommitGolfCandidate.C20B.Select

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The argument block and the inverse at code address `p` (`2949` even, `2961` odd):
the salt words land in scratch and memory at or above 328 is unchanged. -/
theorem perm_cut (o : Oracle) {s : MachineState} {p : Nat} {d : TD} {i : Index}
    (pc : At p s) (hcode : covers p permArgs = true) (hecall : atWord (p+3) = some .ECALL)
    (hp : 4096 + 4 * (p + 3) + 4 < 18446744073709551616)
    (sel : Armed s d i)
    (hon : oddSide (o.permutation.symm (raw (sparse d) i)) = !decide (i.val % 2 = 0)) :
    FixedCut o s 4 33 1 (fun v => At (p+4) v ∧
      SaltAt i v (recoverSalt (sparse d) (perm o) i) ∧
      (∀ x : Word, 328 ≤ x.toNat → v.mem x = s.mem x) ∧
      ∀ r : Reg, r ∉ [Reg.x11, .x12, .x13] → v.getReg r = s.getReg r) := by
  have valid : linearOK s permArgs := by
    simp only [permArgs,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  refine (fixedStraight (o := o) pc hcode valid).bind (m := 1) (d := 30) (r := 1) ?_
  rintro _ ⟨pt,rfl⟩
  apply (fixedOracleCall (o := o) (show At (p+3) (seq s permArgs) from pt) hecall
    (show (seq s permArgs).getReg .x5 = 0 from sel.tag) (inverse_args sel)).imp
  intro u hu
  rw [show (seq s permArgs).getReg .x12 = bv 128 from rfl] at hu
  let ans : BitVec 1600 := o.permutation.symm (raw (sparse d) i)
  change u = writeBits (seq s permArgs) (bv 128) ans at hu
  subst hu
  refine ⟨pc_next pt hp, inverse_salt _ o d i hon, perm_frame ans, ?_⟩
  intro r hr
  rw [writeBits_register]
  cases r <;> first | (simp at hr; done) | rfl

/-- From the parity branch through either specialized arm to its salt copy (`2953` even, `2965` odd). -/
theorem arms_cut (o : Oracle) {h : MachineState} {d : TD} {i : Index} (ph : At 2947 h)
    (stored : Stored d h) (tag : h.getReg .x5 = 0) (side : h.getReg .x1 = bv (i.val%2))
    (ptr : h.getReg .x27 = bv (8589934592+pairAt i+208*(i.val%2)))
    (hon : oddSide (o.permutation.symm (raw (sparse d) i)) = !decide (i.val % 2 = 0)) :
    Reaches o h (fun v => At (if i.val % 2 = 0 then 2953 else 2965) v ∧
      SaltAt i v (recoverSalt (sparse d) (perm o) i) ∧
      (∀ x : Word, 328 ≤ x.toNat → v.mem x = h.mem x) ∧
      (∀ q : Reg, q ∉ [Reg.x6, .x10, .x11, .x12, .x13, .x27] → v.getReg q = h.getReg q) ∧
      v.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2))) := by
  let n := execInstrBr h (.BNE .x1 .x0 48)
  have step : FixedCut o h 1 1 0 (· = n) :=
    fixedOrd ph (i := .BNE .x1 .x0 48) (by decide +kernel) (by simp) (t := n) rfl
  refine step.reaches.bind ?_
  rintro _ rfl
  rcases Nat.mod_two_eq_zero_or_one i.val with e | e
  · have eq : (h.getReg .x1 != h.getReg .x0) = false := by rw [side, e]; rfl
    have pn : At 2948 n := by
      simp only [n, execInstrBr, eq, Bool.false_eq_true, ↓reduceIte]; exact pc_next ph (by decide)
    have nregs (q : Reg) : n.getReg q = h.getReg q := by
      simp only [n, execInstrBr, eq, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
    have nmem : n.mem = h.mem := by
      simp only [n, execInstrBr, eq, Bool.false_eq_true, ↓reduceIte]; rfl
    have ptrn : n.getReg .x27 = bv (8589934592+pairAt i) := by
      rw [nregs, ptr, e, Nat.mul_zero, Nat.add_zero]
    refine (prefE_cut o pn e ptrn).reaches.bind ?_
    rintro w ⟨pw, mw, sw, rw⟩
    have fw (x : Word) : w.mem x = h.mem x := (congrFun mw x).trans (congrFun nmem x)
    have arm : Armed w d i :=
      ⟨stored.frame (fun x _ _ => fw x), by rw [rw _ (by decide), nregs, tag], sw⟩
    apply (perm_cut o (p := 2949) pw permArgsE_code (by decide +kernel) (by decide) arm hon).reaches.imp
    rintro v ⟨pv, sv, fv, rv⟩
    refine ⟨by simp only [e, ↓reduceIte]; exact pv, sv, fun x hx => (fv x hx).trans (fw x), ?_, ?_⟩
    · intro q hq
      cases q <;> first | (simp at hq; done) |
        (rw [rv _ (by decide), rw _ (by decide), nregs])
    · rw [rv _ (by decide), rw _ (by decide), ptrn, e, Nat.mul_zero, Nat.sub_zero]
  · have eq : (h.getReg .x1 != h.getReg .x0) = true := by rw [side, e]; rfl
    have pn : At 2959 n := by
      simp only [n, execInstrBr, eq, ↓reduceIte]
      exact pc_branch ph (signExtend13 48) rfl (by decide +kernel)
    have nregs (q : Reg) : n.getReg q = h.getReg q := by
      simp only [n, execInstrBr, eq, ↓reduceIte, MachineState.getReg_setPC]
    have nmem : n.mem = h.mem := by
      simp only [n, execInstrBr, eq, ↓reduceIte]; rfl
    have ptrn : n.getReg .x27 = bv (8589934592+pairAt i+208) := by
      rw [nregs, ptr, e, Nat.mul_one]
    refine (prefO_cut o pn e ptrn).reaches.bind ?_
    rintro w ⟨pw, mw, xw, sw, rw⟩
    have fw (x : Word) : w.mem x = h.mem x := (congrFun mw x).trans (congrFun nmem x)
    have arm : Armed w d i :=
      ⟨stored.frame (fun x _ _ => fw x), by rw [rw _ (by decide), nregs, tag], sw⟩
    apply (perm_cut o (p := 2961) pw permArgsO_code (by decide +kernel) (by decide) arm hon).reaches.imp
    rintro v ⟨pv, sv, fv, rv⟩
    refine ⟨by simp only [e, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact pv,
      sv, fun x hx => (fv x hx).trans (fw x), ?_, ?_⟩
    · intro q hq
      cases q <;> first | (simp at hq; done) |
        (rw [rv _ (by decide), rw _ (by decide), nregs])
    · rw [rv _ (by decide), xw, e, Nat.mul_one]

/-- The index read and the inverse are valid for any matching trapdoor.
The frame covers the next index, retained nodes, prior output and all
other groups, even when the next position reuses this very pair. -/
theorem recover_record (o : Oracle) {s : MachineState} {r : Published} {i : Index}
    {m : Message} {salts : CompleteSaltTape120} {idx a b u : Nat}
    (matchesD : Matches o m salts r)
    (pc : At 2943 s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (trap : s.getReg .x9 = 8589934592)
    (pairs : s.getReg .x28 = 9126805504)
    (source : s.getReg .x18 = bv idx) (valid : Readable idx)
    (load : wordAt s idx = bv i.val) (cur : Cursor a b u s) (k : Consts s) :
    Reaches o s (fun v => At (if i.val % 2 = 0 then 2953 else 2965) v ∧
      SaltAt i v (salts i) ∧ Stored r.2 v ∧
      (∀ x : Word, 328 ≤ x.toNat → v.mem x = s.mem x) ∧
      Rest s v ∧ Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧
      v.getReg .x19 = bv i.val ∧ WithIndex v ∧
      v.getReg .x27 = bv (8589934592+pairAt i-32*(i.val%2))) := by
  have hon : oddSide (o.permutation.symm (raw (sparse r.2) i)) = !decide (i.val % 2 = 0) := by
    have hs : raw (sparse r.2) i = (perm o).forward (input o.compression i (messageWords m i) (salts i)) :=
      matchesD.2.z i
    change oddSide ((perm o).inverse (raw (sparse r.2) i)) = _
    rw [hs, (perm o).leftInverse, oddSide_input]; rfl
  refine (head_values o pc pairs source valid load k).reaches.bind ?_
  rintro h ⟨ph,mh,xh,sh,ph27,rh⟩
  have sth : Stored r.2 h := stored.frame (fun x _ _ => congrFun mh x)
  have tagh : h.getReg .x5 = 0 := (rh _ (by decide)).trans tag
  apply (arms_cut o ph sth tagh sh ph27 hon).imp
  rintro v ⟨pv,salt,fv,rv,xv⟩
  have frame (x : Word) (hx : 328 ≤ x.toNat) : v.mem x = s.mem x := (fv x hx).trans (congrFun mh x)
  have R : ∀ q : Reg, q ∉ [Reg.x1, .x6, .x10, .x11, .x12, .x13, .x19, .x27] →
      v.getReg q = s.getReg q := by
    intro q hq
    cases q <;> first | (simp at hq; done) | (rw [rv _ (by decide), rh _ (by decide)])
  have idxreg : v.getReg .x19 = bv i.val := (rv _ (by decide)).trans xh
  have lim : i.val < 16777216 := i.isLt
  have num : (v.getReg .x19).toNat < 16777216 := by rw [idxreg,bv,BitVec.toNat_ofNat]; omega
  have z : recoverSalt (sparse r.2) (perm o) i = salts i := read_salt matchesD.2 i
  rw [z] at salt
  refine ⟨pv,salt,stored.frame (fun x lo _ => frame x (by omega)),frame,
    ⟨fun x lo _ => frame x (by omega),R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),
      R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),?_⟩,
    ⟨(R _ (by decide)).trans cur.fast,(R _ (by decide)).trans cur.slow,(R _ (by decide)).trans cur.used⟩,
    R _ (by decide),idxreg,⟨(R _ (by decide)).trans tag,(R _ (by decide)).trans trap,
      (R _ (by decide)).trans pairs,num⟩,xv⟩
  unfold Hi
  rw [R .x4 (by decide), R .x29 (by decide), R .x31 (by decide), R .x8 (by decide), R .x30 (by decide),
    R .x7 (by decide)]

end C20B
