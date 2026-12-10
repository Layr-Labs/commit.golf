import CommitGolfCandidate.C7Keys
import CommitGolfCandidate.C7Bits

/-! # C7: one tree level of the record loop

Templates of the level blocks of the frozen checker (each instance is matched against the image by
`decide` in `C7Layout`), and their effect: each level calls the compression on the 64-byte buffer
`KB`, stores the normalized reply into the half of `KB` selected by the next parity bit, and fills
the other half with the next sibling (three proof words and a bit-stream read). -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ### Templates -/

def pro (h : Nat) : List Instr :=
  [.SRLI .x6 .x27 (BitVec.ofNat 6 h), .ANDI .x6 .x6 1#12, .SLLI .x6 .x6 5#6, .ADD .x7 .x26 .x6, .SUB .x1 .x26 .x6,
   .ADDI .x1 .x1 32#12]
def call0 : List Instr := [.ADDI .x10 .x26 0#12, .ADDI .x12 .x7 0#12, .ECALL]
def copy3 (o : Nat) : List Instr :=
  [.LD .x29 .x21 (BitVec.ofNat 12 o), .SD .x1 .x29 0#12, .LD .x29 .x21 (BitVec.ofNat 12 (o + 8)), .SD .x1 .x29 8#12,
   .LD .x29 .x21 (BitVec.ofNat 12 (o + 16)), .SD .x1 .x29 16#12]
def lvWide (h o : Nat) : List Instr := pro h ++ call0 ++ [.SH .x7 .x0 30#12] ++ copy3 o
def lvNarrow (h o : Nat) : List Instr :=
  pro h ++ call0 ++ [.LWU .x29 .x7 28#12, .AND .x29 .x29 .x4, .SW .x7 .x29 28#12] ++ copy3 o
def lvFull : List Instr := pro 1 ++ call0 ++ copy3 48 ++ [.LD .x29 .x21 72#12, .SD .x1 .x29 24#12]

/-- `store_padLow` with its top word in the normal form of the symbolic run. -/
theorem store_padLow' (y : BitVec 256) :
    packDigestWords (fun i : Fin 4 => if i.val = 3 then replaceHalfword (y.extractLsb' 192 64) 3 0#16 else digestWords y i) =
      padLow y :=
  store_padLow y

/-- A masked top word in the normal form of the symbolic run. -/
theorem mask_norm (y : BitVec 256) (M : Word) :
    packDigestWords (fun i : Fin 4 => if i.val = 3 then replaceWord32 (y.extractLsb' 192 64) 1
        (BitVec.setWidth 32 (BitVec.setWidth 64 (extractWord32 (y.extractLsb' 192 64) 1) &&& M)) else digestWords y i) =
      packDigestWords (fun i => if i.val = 3 then maskTop M (digestWords y 3) else digestWords y i) :=
  rfl

/-! ### Fixed registers and frames -/

structure LR (a : AS) : Prop where
  x4 : a.get .x4 = 16383#64
  x5 : a.get .x5 = 0#64
  x11 : a.get .x11 = 64#64
  x13 : a.get .x13 = 0#64
  x20 : a.get .x20 = 2048#64
  x26 : a.get .x26 = 2560#64

/-- The registers a level may change. -/
def lvRegs : List Reg := [.x1, .x6, .x7, .x10, .x12, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

theorem LR.of_frame {a a' : AS} (lr : LR a) (h : ∀ g, g ∉ lvRegs → a'.get g = a.get g) : LR a' :=
  ⟨(h _ (by decide)).trans lr.x4, (h _ (by decide)).trans lr.x5, (h _ (by decide)).trans lr.x11,
    (h _ (by decide)).trans lr.x13, (h _ (by decide)).trans lr.x20, (h _ (by decide)).trans lr.x26⟩

theorem br_sub : ∀ g : Reg, g ∈ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → g ∈ lvRegs := by decide

theorem frame_two {a a1 a2 : AS} {ops : List Instr} (oracle : Oracle) {rows : List PublicRow}
    (e1 : a1 = (crun oracle (a, rows) ops).1) (hops : ∀ x ∈ Dsts ops, x ∈ lvRegs)
    (h2 : ∀ g, g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → a2.get g = a1.get g) :
    ∀ g, g ∉ lvRegs → a2.get g = a.get g := by
  intro g hg
  rw [h2 g (fun h => hg (br_sub g h)), e1, crun_get_of_not_mem oracle ops _ g (fun h => hg (hops g h))]

/-! ### A wide level (parent heights 2–5) -/

set_option maxHeartbeats 2000000 in
theorem lvl_wide (oracle : Oracle) {k h o : Nat} (hc : CodeAt k (lvWide h o ++ bitRead 48)) (hk : k + 34 ≤ 5830)
    (h1 : 1 ≤ h) (h2 : h < 24) (ho : o + 16 < 2048)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 34) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      (∃ s', s'.toNat < 2 ^ 240 ∧
        KB a'.m (P / 2 ^ h % 2) (padLow (oracle.compression (packWords8 (window a.m 320)))) s') →
      R (st', rows ++ [.compression (packWords8 (window a.m 320)) (oracle.compression (packWords8 (window a.m 320)))])) :
    Reach oracle (st, rows) R := by
  have hcA : CodeAt k (lvWide h o) := hc.left
  have hcB : CodeAt (k + 16) (bitRead 48) := hc.right
  have hP64 : P < 18446744073709551616 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (lvWide h o), x ∈ lvRegs := by
    simp [Dsts, dst, lvWide, pro, call0, copy3, lvRegs]
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ h) with hq | hq <;>
  · refine reach_run_then oracle hs hpc rfl hcA (by show k + 16 ≤ 5830; omega) ?_ ?_
    · simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    intro st1 hs1 hpc1
    refine bitread oracle hcB (by omega) (by norm_num) (by norm_num) hs1 hpc1 (D := 324 - 4 * (P / 2 ^ h % 2)) ?_
      (by rw [hq]; norm_num) ?_
    · rw [hq]
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    intro st2 a2 t hs2 hpc2 ht hm hg
    simp only [hq, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hm
    have erows : (crun oracle (a, rows) (lvWide h o)).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st2 a2 hs2 (hpc2.trans (by omega)) (frame_two (ops := lvWide h o) oracle rfl hops hg) ?_ ?_
    · intro X hX
      rw [hm]
      simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    · rw [hq]
      refine ⟨_, W4_lt (r := 48) ?_, ?_, rfl⟩
      · simp only [hm, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, ww_same]
        exact ht
      · refine Eq.trans ?_ (store_padLow' _)
        unfold W4
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvWide, pro, call0, copy3, List.cons_append, List.nil_append, window]
          c7run [h27, x5, x11, x13, x20, x26, hq]

/-! ### A narrow level (parent heights 6–8) -/

set_option maxHeartbeats 2000000 in
theorem lvl_narrow (oracle : Oracle) {k h o : Nat} (hc : CodeAt k (lvNarrow h o ++ bitRead 46)) (hk : k + 36 ≤ 5830)
    (h1 : 1 ≤ h) (h2 : h < 24) (ho : o + 16 < 2048)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 36) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      (∃ s', s'.toNat < 2 ^ 238 ∧
        KB a'.m (P / 2 ^ h % 2) (narrowStore (oracle.compression (packWords8 (window a.m 320)))) s') →
      R (st', rows ++ [.compression (packWords8 (window a.m 320)) (oracle.compression (packWords8 (window a.m 320)))])) :
    Reach oracle (st, rows) R := by
  have hcA : CodeAt k (lvNarrow h o) := hc.left
  have hcB : CodeAt (k + 18) (bitRead 46) := hc.right
  have hP64 : P < 18446744073709551616 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts (lvNarrow h o), x ∈ lvRegs := by
    simp [Dsts, dst, lvNarrow, pro, call0, copy3, lvRegs]
  rcases Nat.mod_two_eq_zero_or_one (P / 2 ^ h) with hq | hq <;>
  · refine reach_run_then oracle hs hpc rfl hcA (by show k + 18 ≤ 5830; omega) ?_ ?_
    · simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x4, x5, x11, x13, x20, x26, hq]
    intro st1 hs1 hpc1
    refine bitread oracle hcB (by omega) (by norm_num) (by norm_num) hs1 hpc1 (D := 324 - 4 * (P / 2 ^ h % 2)) ?_
      (by rw [hq]; norm_num) ?_
    · rw [hq]
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x4, x5, x11, x13, x20, x26, hq]
    intro st2 a2 t hs2 hpc2 ht hm hg
    simp only [hq, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hm
    have erows : (crun oracle (a, rows) (lvNarrow h o)).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x4, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st2 a2 hs2 (hpc2.trans (by omega)) (frame_two (ops := lvNarrow h o) oracle rfl hops hg) ?_ ?_
    · intro X hX
      rw [hm]
      simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x4, x5, x11, x13, x20, x26, hq]
    · rw [hq]
      refine ⟨_, W4_lt (r := 46) ?_, ?_, rfl⟩
      · simp only [hm, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, ww_same]
        exact ht
      · refine Eq.trans ?_ ((mask_norm _ _).trans (store_narrow _))
        unfold W4
        congr 1
        funext i
        rw [hm]
        fin_cases i <;>
        · simp only [lvNarrow, pro, call0, copy3, List.cons_append, List.nil_append, window, maskTop]
          c7run [h27, x4, x5, x11, x13, x20, x26, hq]

/-! ### Level 1 (the full reply) -/

set_option maxHeartbeats 2000000 in
theorem lvl_full (oracle : Oracle) {k : Nat} (hc : CodeAt k lvFull) (hk : k + 17 ≤ 5830)
    {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a) (hpc : st.pc.toNat = 4096 + 4 * k)
    (lr : LR a) {P : Nat} (hP : P < 2 ^ 24) (h27 : a.get .x27 = BitVec.ofNat 64 P) {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 17) →
      (∀ g, g ∉ lvRegs → a'.get g = a.get g) → (∀ X, X < 320 ∨ 328 ≤ X → a'.m X = a.m X) →
      (∃ s', KB a'.m (P / 2 % 2) (oracle.compression (packWords8 (window a.m 320))) s') →
      R (st', rows ++ [.compression (packWords8 (window a.m 320)) (oracle.compression (packWords8 (window a.m 320)))])) :
    Reach oracle (st, rows) R := by
  have hP64 : P < 18446744073709551616 := by omega
  obtain ⟨x4, x5, x11, x13, x20, x26⟩ := lr
  have hops : ∀ x ∈ Dsts lvFull, x ∈ lvRegs := by
    simp [Dsts, dst, lvFull, pro, call0, copy3, lvRegs]
  rcases Nat.mod_two_eq_zero_or_one (P / 2) with hq | hq <;>
  · refine reach_run oracle hs hpc rfl hc (by show k + 17 ≤ 5830; omega) (by show 0 < 17; omega) ?_ ?_
    · simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    intro st1 hs1 hpc1
    have erows : (crun oracle (a, rows) lvFull).2 = rows ++ [.compression (packWords8 (window a.m 320))
        (oracle.compression (packWords8 (window a.m 320)))] := by
      simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    rw [erows]
    refine hR st1 _ hs1 hpc1 (fun g hg => crun_get_of_not_mem oracle _ _ g (fun h => hg (hops g h))) ?_ ?_
    · intro X hX
      simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
      c7run [h27, x5, x11, x13, x20, x26, hq]
    · rw [hq]
      refine ⟨_, ?_, rfl⟩
      refine W4_of (fun i => ?_)
      fin_cases i <;>
      · simp only [lvFull, pro, call0, copy3, List.cons_append, List.nil_append]
        c7run [h27, x5, x11, x13, x20, x26, hq]

end CommitGolfCandidate.C7
