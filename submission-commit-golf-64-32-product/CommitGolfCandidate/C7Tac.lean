import CommitGolfCandidate.C7Words

/-! # C7: the symbolic-run simp set, and register frames of abstract runs

`c7run [facts]` evaluates `crun` on a concrete or template instruction list by rewriting with
checked equations only (it is `simp only` with a fixed lemma list and an arithmetic discharger).
`crun_get_of_not_mem` gives register frames syntactically: a run never changes a register that
no instruction of the list writes. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling

set_option autoImplicit false

theorem wwin_in {n : Nat} (m : Memory) (start : Nat) (w : Words n) (X : Nat) (h1 : start ≤ X) (h2 : X < start + n) :
    writeWindow m start w X = w ⟨X - start, by omega⟩ := by
  simp [writeWindow, h1, h2]

theorem wwin_out {n : Nat} (m : Memory) (start : Nat) (w : Words n) (X : Nat) (h : X < start ∨ start + n ≤ X) :
    writeWindow m start w X = m X := by
  unfold writeWindow
  split
  · omega
  · rfl

theorem sx12_small (o : Nat) (h : o < 2048) : BitVec.signExtend 64 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  simp; omega

theorem and1_any (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  omega

theorem zero64 : (0 : Word) = 0#64 := rfl

/-- Symbolic evaluation of abstract runs. -/
syntax "c7run" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| c7run [$ls,*]) =>
    `(tactic| simp (config := { decide := true }) (disch := first | decide | omega) only [crun_cons, crun_nil, cstep,
      acall, isEcall, cvalid, CValid, AS.get_mk, wwin_in, wwin_out, sx12_small, astep, ea, AS.get_set_self,
      AS.get_set_ne, AS.set_x0, AS.get_x0, AS.m_set, AS.m_st8, AS.get_st8, ww_same, ww_ne, signExtend12,
      BitVec.reduceSignExtend, BitVec.reduceZeroExtend, BitVec.reduceShiftLeft, BitVec.reduceSetWidth,
      BitVec.ofNat_add_ofNat, ofNat_toNat_lt, Nat.mul_add_div, shl_ofNat, shr_ofNat, and1_any, sub_ofNat, zero64,
      Nat.mod_eq_of_lt, Bool.false_eq_true, false_implies, BitVec.reduceToNat, BitVec.toNat_ofNat, Nat.reducePow,
      BitVec.truncate_eq_setWidth, Fin.isValue, digestWords, replyWords, Fin.val_mk,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.add_zero, Nat.zero_add, Nat.mul_div_cancel_left,
      and_true, true_and, and_self, ↓reduceIte, ↓reduceDIte, true_implies, forall_const, $ls,*])

/-! ### Register frames -/

/-- The register a straight instruction writes. -/
def dst : Instr → Option Reg
  | .ADD rd .. => some rd | .SUB rd .. => some rd | .SLL rd .. => some rd | .SRL rd .. => some rd
  | .AND rd .. => some rd | .OR rd .. => some rd | .SLTU rd .. => some rd | .MUL rd .. => some rd
  | .ADDI rd .. => some rd | .ANDI rd .. => some rd | .SLTIU rd .. => some rd | .SLLI rd .. => some rd
  | .SRLI rd .. => some rd | .LUI rd .. => some rd | .LD rd .. => some rd | .LWU rd .. => some rd
  | .LBU rd .. => some rd
  | _ => none

def Dsts (ops : List Instr) : List Reg := ops.filterMap dst

theorem astep_get_other (a : AS) (i : Instr) (r : Reg) (h : dst i ≠ some r) : (astep a i).get r = a.get r := by
  cases i <;> simp only [astep, dst, AS.get_st8] at h ⊢ <;> exact AS.get_set_ne _ _ (fun e => h (by rw [e]))

theorem cstep_get_other (oracle : Oracle) (c : AS × List PublicRow) (i : Instr) (r : Reg) (h : dst i ≠ some r) :
    (cstep oracle c i).1.get r = c.1.get r := by
  cases i <;> first
    | exact astep_get_other c.1 _ r h
    | (show (acall oracle c.1 c.2).1.get r = c.1.get r
       unfold acall; split <;> exact AS.get_mk _ _ _)

theorem crun_get_of_not_mem (oracle : Oracle) :
    ∀ (ops : List Instr) (c : AS × List PublicRow) (r : Reg), r ∉ Dsts ops → (crun oracle c ops).1.get r = c.1.get r
  | [], _, _, _ => rfl
  | i :: is, c, r, h => by
    have h' : dst i ≠ some r ∧ r ∉ Dsts is := by
      unfold Dsts at h
      rw [List.filterMap_cons] at h
      cases e : dst i with
      | none => exact ⟨by simp, by rw [e] at h; exact h⟩
      | some d =>
        rw [e] at h
        refine ⟨fun e2 => h (by rw [Option.some.inj e2]; exact List.mem_cons_self), fun e2 => h (List.mem_cons_of_mem _ e2)⟩
    rw [crun_cons, crun_get_of_not_mem oracle is _ r h'.2, cstep_get_other oracle c i r h'.1]

/-! ### Rows of runs only grow -/

theorem acall_rows (oracle : Oracle) (a : AS) (rows : List PublicRow) : ∃ t, (acall oracle a rows).2 = rows ++ t := by
  unfold acall; split <;> exact ⟨_, rfl⟩

theorem crun_rows (oracle : Oracle) :
    ∀ (ops : List Instr) (c : AS × List PublicRow), ∃ t, (crun oracle c ops).2 = c.2 ++ t
  | [], c => ⟨[], by simp [crun_nil]⟩
  | i :: is, c => by
    obtain ⟨t1, e1⟩ : ∃ t, (cstep oracle c i).2 = c.2 ++ t := by
      cases i <;> first | exact acall_rows oracle c.1 c.2 | exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨t2, e2⟩ := crun_rows oracle is (cstep oracle c i)
    exact ⟨t1 ++ t2, by rw [crun_cons, e2, e1, List.append_assoc]⟩

/-! ### Straight runs inside `Reach` -/

theorem op_of_straight {ops : List Instr} (h : ops.all Straight = true) : ops.all Op = true := by
  rw [List.all_eq_true] at h ⊢
  intro i hi
  simp [Op, h i hi]

theorem crun_straight (oracle : Oracle) : ∀ (ops : List Instr) (a : AS) (rows : List PublicRow),
    ops.all Straight = true → crun oracle (a, rows) ops = (arun a ops, rows)
  | [], _, _, _ => rfl
  | i :: is, a, rows, h => by
    have h' : Straight i = true ∧ is.all Straight = true := by simpa using h
    rw [crun_cons, cstep_straight oracle _ h'.1, arun_cons]
    exact crun_straight oracle is _ rows h'.2

theorem cvalid_straight (oracle : Oracle) : ∀ (ops : List Instr) (c : AS × List PublicRow),
    ops.all Straight = true → CValid oracle c ops
  | [], _, _ => trivial
  | i :: is, c, h => by
    have h' : Straight i = true ∧ is.all Straight = true := by simpa using h
    refine ⟨fun e => ?_, cvalid_straight oracle is _ h'.2⟩
    cases i <;> simp_all [isEcall, Straight]

theorem reach_arun_then (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hS : ops.all Straight = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830)
    (hR : ∀ st', Sim st' (arun a ops) → st'.pc.toNat = 4096 + 4 * (k + ops.length) → Reach oracle (st', rows) R) :
    Reach oracle (st, rows) R := by
  refine reach_run_then oracle hs hpc (op_of_straight hS) hc hk (cvalid_straight oracle _ _ hS) ?_
  rw [crun_straight oracle _ _ _ hS]
  exact hR

theorem reach_arun (oracle : Oracle) {ops : List Instr} {st : MachineState} {a : AS} {rows : List PublicRow}
    {k : Nat} {R : Cfg → Prop} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k) (hS : ops.all Straight = true)
    (hc : CodeAt k ops) (hk : k + ops.length ≤ 5830) (hne : 0 < ops.length)
    (hR : ∀ st', Sim st' (arun a ops) → st'.pc.toNat = 4096 + 4 * (k + ops.length) → R (st', rows)) :
    Reach oracle (st, rows) R := by
  refine reach_run oracle hs hpc (op_of_straight hS) hc hk hne (cvalid_straight oracle _ _ hS) ?_
  rw [crun_straight oracle _ _ _ hS]
  exact hR

theorem arun_get_of_not_mem : ∀ (ops : List Instr) (a : AS) (r : Reg), r ∉ Dsts ops → (arun a ops).get r = a.get r
  | [], _, _, _ => rfl
  | i :: is, a, r, h => by
    have h' : dst i ≠ some r ∧ r ∉ Dsts is := by
      unfold Dsts at h
      rw [List.filterMap_cons] at h
      cases e : dst i with
      | none => exact ⟨by simp, by rw [e] at h; exact h⟩
      | some d =>
        rw [e] at h
        refine ⟨fun e2 => h (by rw [Option.some.inj e2]; exact List.mem_cons_self), fun e2 => h (List.mem_cons_of_mem _ e2)⟩
    rw [arun_cons, arun_get_of_not_mem is _ r h'.2, astep_get_other a i r h'.1]

theorem pc_setPC (st : MachineState) (p : Word) : (st.setPC p).pc = p := rfl

/-! ### Code positions -/

theorem CodeAt.left {k : Nat} {xs ys : List Instr} (h : CodeAt k (xs ++ ys)) : CodeAt k xs := fun i hi => by
  have := h i (by simp; omega)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  exact this

theorem CodeAt.right {k : Nat} {xs ys : List Instr} (h : CodeAt k (xs ++ ys)) : CodeAt (k + xs.length) ys :=
  fun i hi => by
    have := h (xs.length + i) (by simp; omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show xs.length + i - xs.length = i by omega, ← Nat.add_assoc] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    exact this

theorem CodeAt.head {k : Nat} {i : Instr} {is : List Instr} (h : CodeAt k (i :: is)) : C6.prog.getD k .ECALL = i := by
  simpa using h 0 (by simp)

theorem CodeAt.tail {k : Nat} {i : Instr} {is : List Instr} (h : CodeAt k (i :: is)) : CodeAt (k + 1) is :=
  CodeAt.right (xs := [i]) h

end CommitGolfCandidate.C7
