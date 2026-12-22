import CommitGolfCandidate.C20C.RecLoop
set_option linter.deprecated false

/-! # C20-C. Frontier filling (pc 5221–5273) for an arbitrary input

`FPKept`, `FieldStart`, `start_field`, `FieldEnd` and `field_end` are ported verbatim from
C20-E (`CommitGolfCandidate/C20E/FieldStart.lean` sha256 0cb84bf0…, `FieldEnd.lean` sha256
9b735da5…, checked in the C20-E lane on 2026-12-14). They depend only on C20-C helpers. Porting
them avoids importing C20-E's 45-module chain, which includes honest-run structures. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048


set_option maxHeartbeats 4000000

def FPKept (q : Reg) := q ≠ .x1 ∧ q ≠ .x2 ∧ q ≠ .x3 ∧ q ≠ .x4 ∧
  q ≠ .x15 ∧ q ≠ .x22 ∧ q ≠ .x23

structure FieldStart (s t : MachineState) (A B D u r : Nat) : Prop where
  x1 : t.getReg .x1 = s.getMem (bv B) >>> u
  x2 : t.getReg .x2 = bv (u+r)
  x3 : t.getReg .x3 = bv 64
  x15 : t.getReg .x15 = bv (A+24)
  x22 : t.getReg .x22 = bv B
  x23 : t.getReg .x23 = bv u
  x27 : t.getReg .x27 = bv D
  mem0 : t.getMem (bv D) = s.getMem (bv A)
  mem1 : t.getMem (bv (D+8)) = s.getMem (bv (A+8))
  mem2 : t.getMem (bv (D+16)) = s.getMem (bv (A+16))
  regs : ∀ q, FPKept q → t.getReg q = s.getReg q
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → (a+8 ≤ D ∨ D+24 ≤ a) → t.getMem (bv a) = s.getMem (bv a)

/-- Frontier nodes use the level bit reader with a variable destination
in the cap array. -/
theorem start_field (o : Oracle) {p A B D u r : Nat} {s : MachineState}
    (pc : At p s) (code : covers p (fp1 .x27 r) = true)
    (r15 : s.getReg .x15 = bv A) (r22 : s.getReg .x22 = bv B)
    (r23 : s.getReg .x23 = bv u) (r27 : s.getReg .x27 = bv D)
    (hu : u < 64) (hr : r < 64)
    (ad : D%8=0) (hd : D+32 ≤ 49152)
    (aa : A%8=0) (la : 49152 ≤ A) (ha : A+32 ≤ 68719476736)
    (ab : B%8=0) (lb : 49152 ≤ B) (hb : B+16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p+11) t ∧ FieldStart s t A B D u r := by
  have er := se12 r (by omega)
  have eu : (bv u).toNat % 64 = u := by rw [bv_toNat (by omega)];omega
  have ok : linearOK s (fp1 .x27 r) := by sym [fp1,r15,r22,r23,r27,er,eu]
  obtain ⟨run,a⟩ := straight (o := o) pc code ok
  refine ⟨_,run,a,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (sym [fp1,r15,r22,r23,r27,er,eu];first | done | rfl)
  · rintro q ⟨h1,h2,h3,_,h15,_,_⟩
    have a1 := Ne.symm h1
    have a2 := Ne.symm h2
    have a3 := Ne.symm h3
    have a15 := Ne.symm h15
    sym [fp1,h1,h2,h3,h15,a1,a2,a3,a15]
  · intro x ax hx out;sym [fp1,r15,r22,r23,r27,er,eu]


set_option maxHeartbeats 4000000
structure FieldEnd (s t : MachineState) (B D u r : Nat) : Prop where
  x22 : t.getReg .x22 = bv (B+8*((u+r)/64))
  x23 : t.getReg .x23 = bv ((u+r)%64)
  top : (t.getMem (bv (D+24))).toNat = window2 (s.getMem (bv B)) (s.getMem (bv (B+8))) u r
  regs : ∀ q, FPKept q → t.getReg q = s.getReg q
  x15 : t.getReg .x15 = s.getReg .x15
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → a ≠ D+24 → t.getMem (bv a) = s.getMem (bv a)

theorem field_end (o : Oracle) {p B D u r : Nat} {s : MachineState} (pc : At p s)
    (code : covers p ([.BLTU .x2 .x3 28] ++ (fp2 ++ fp3 .x27 r)) = true)
    (y1 : s.getReg .x1 = s.getMem (bv B) >>> u)
    (y2 : s.getReg .x2 = bv (u+r)) (y3 : s.getReg .x3 = bv 64)
    (y22 : s.getReg .x22 = bv B) (y23 : s.getReg .x23 = bv u) (y27 : s.getReg .x27 = bv D)
    (hu : u < 64) (hr : r < 64) (hr1 : 1 ≤ r)
    (ad : D%8=0) (hd : D+32 ≤ 49152) (ab : B%8=0) (hb : B+16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p+11) t ∧ FieldEnd s t B D u r := by
  obtain ⟨op,c⟩ := covers_at code
  change covers (p+1) (fp2 ++ fp3 .x27 r) = true at c
  have f := (covers_append _ _ _).mp c
  have c3 : covers (p+7) (fp3 .x27 r) = true := f.2
  have lt := instr_lt (covers_at c3).1
  have st := one_step (o := o) pc op (by simp) (branch_ok _ _ _ _)
  have es : (BitVec.ofNat 6 (64-r)).toNat = 64-r := by rw [BitVec.toNat_ofNat];omega
  by_cases small : u+r < 64
  · have cond : BitVec.ult (s.getReg .x2) (s.getReg .x3) = true := by
      rw [y2,y3,ult_bv (by omega) (by omega)];simp [small]
    have j : execInstrBr s (.BLTU .x2 .x3 28) = s.setPC (s.pc+bv (4*7)) := by
      simp only [execInstrBr,cond];rfl
    rw [j] at st
    let v := s.setPC (s.pc+bv (4*7))
    have a : At (p+7) v := at_jump pc (by omega) _ rfl
    have ok : linearOK v (fp3 .x27 r) := by sym [v,fp3,y27,es]
    obtain ⟨R,A⟩ := straight (o := o) a c3 ok
    refine ⟨_,st.trans R,A,?_,?_,?_,?_,?_,?_⟩
    · rw [Nat.div_eq_of_lt small];exact y22
    · rw [Nat.mod_eq_of_lt small];sym [v,fp3,y2]
    · sym [v,fp3,es,y1,y2,y27];exact window_small _ _ u r small hr1
    · rintro q ⟨h1,_,_,_,_,_,h23⟩
      have a1 := Ne.symm h1
      have a23 := Ne.symm h23
      sym [v,fp3,h1,h23,a1,a23]
    · sym [v,fp3]
    · intro b bl bh ne;sym [v,fp3,es,y1,y2,y27]
  · have cond : BitVec.ult (s.getReg .x2) (s.getReg .x3) = false := by
      rw [y2,y3,ult_bv (by omega) (by omega)];simp [small]
    have j : execInstrBr s (.BLTU .x2 .x3 28) = s.setPC (s.pc+4) := by
      simp only [execInstrBr,cond];rfl
    rw [j] at st
    let v := s.setPC (s.pc+4)
    have a : At (p+1) v := at_step pc (by omega)
    have ev : (bv (64-u)).toNat % 64 = 64-u := by rw [bv_toNat (by omega)];omega
    have em : bv 64 - bv u = bv (64-u) := bv_sub' (by omega) (by omega)
    have ex : bv (u+r) + bv 18446744073709551552 = bv (u+r-64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,bv_toNat (by omega),bv_toNat (by omega),bv_toNat (by omega)];omega
    have ok : linearOK v (fp2 ++ fp3 .x27 r) := by
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    obtain ⟨R,A⟩ := straight (o := o) a c ok
    refine ⟨_,st.trans R,A,?_,?_,?_,?_,?_,?_⟩
    · rw [show (u+r)/64=1 by omega]
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · rw [show (u+r)%64=u+r-64 by omega]
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
      exact window_cross _ _ u r hu hr (by omega) hr1
    · rintro q ⟨h1,h2,h3,h4,_,h22,h23⟩
      have a1 := Ne.symm h1
      have a2 := Ne.symm h2
      have a3 := Ne.symm h3
      have a4 := Ne.symm h4
      have a22 := Ne.symm h22
      have a23 := Ne.symm h23
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex,h1,h2,h3,h4,h22,h23,a1,a2,a3,a4,a22,a23]
    · symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · intro b bl bh ne;symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]


/-! ### Queue head, jump and latch (generic forms of C20-E `queueHead`, `frontier_jump`,
`frontier_latch`) -/

def queueCode : List Instr :=
  [.LHU .x26 .x20 0, .SLLI .x27 .x26 5, .ADD .x27 .x9 .x27, .ADDI .x1 .x0 256]

/-- Registers a frontier entry leaves unchanged. -/
def FKept (q : Reg) : Prop := FPKept q ∧ q ≠ .x20 ∧ q ≠ .x26 ∧ q ≠ .x27

theorem queue_run (o : Oracle) {s : MachineState} {a b n : Nat} (pc : At 5221 s)
    (r20 : s.getReg .x20 = bv a) (r21 : s.getReg .x21 = bv b) (lt : a < b) (hb : b < W64)
    (ha : a + 2 ≤ 68719476736) (al2 : a % 2 = 0) (r9 : s.getReg .x9 = bv 16384) (hn : (s.getHalfword (bv a)).toNat = n) (hn5 : n < 1024) :
    ∃ t, Reach o s t [] ∧ At (if n < 256 then 5250 else 5227) t ∧
      t.getReg .x27 = bv (16384 + 32 * n) ∧
      (∀ q, q ≠ .x1 → q ≠ .x26 → q ≠ .x27 → t.getReg q = s.getReg q) ∧
      (∀ c, t.getMem c = s.getMem c) := by
  have op : instr 5221 = some (.BEQ .x20 .x21 (BitVec.ofNat 13 (4 * 53))) := by decide +kernel
  obtain ⟨u, r, a', G, M, _⟩ := beq_to (o := o) 53 pc op (by decide) (by decide) (by decide)
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [r20, r21, Ne, bv_inj (by omega) hb]; omega
  rw [if_neg ne] at a'
  have u20 : u.getReg .x20 = bv a := by rw [G]; exact r20
  have u9 : u.getReg .x9 = bv 16384 := by rw [G]; exact r9
  have uh : (u.getHalfword (bv a)).toNat = n := by
    unfold MachineState.getHalfword MachineState.getMem; rw [show u.mem = s.mem from funext M]; exact hn
  have ok : linearOK u queueCode := by sym [queueCode, u20]
  obtain ⟨rv, av⟩ := straight (o := o) (show At 5222 u from a')
    (show covers 5222 queueCode = true by decide +kernel) ok
  have lhu : (u.getHalfword (bv a)).zeroExtend 64 = bv n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), uh, bv_toNat (by omega)]
  have sh : bv n <<< (5 : Nat) = bv (n * 32) := bv_shl 5 (by norm_num; omega)
  obtain ⟨v, hv⟩ : ∃ v, v = seq u queueCode := ⟨_, rfl⟩
  rw [← hv] at rv av
  have x26 : v.getReg .x26 = bv n := by rw [hv]; sym [queueCode, u20, lhu]
  have x27 : v.getReg .x27 = bv (16384 + 32 * n) := by
    rw [hv]; sym [queueCode, u20, lhu, sh, u9]; congr 1; omega
  have x1 : v.getReg .x1 = bv 256 := by rw [hv]; rfl
  have vm : ∀ c, v.getMem c = u.getMem c := fun c => by rw [hv]; rfl
  have vg : ∀ q, q ≠ .x1 → q ≠ .x26 → q ≠ .x27 → v.getReg q = u.getReg q := by
    intro q h1 h26 h27
    rw [hv]
    simp only [queueCode, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h27)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h27)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h26)]
  have op2 : instr 5226 = some (.BLTU .x26 .x1 96) := by decide +kernel
  have run := one_step (o := o) (show At 5226 v from av) op2 (by simp) (branch_ok _ _ _ _)
  have cond : BitVec.ult (v.getReg .x26) (v.getReg .x1) = decide (n < 256) := by
    rw [x26, x1, ult_bv (by omega) (by decide)]
  have step : ∃ w, Reach o v (v.setPC w) [] ∧ At (if n < 256 then 5250 else 5227) (v.setPC w) := by
    by_cases small : n < 256
    · rw [if_pos small]
      simp only [execInstrBr, cond, decide_eq_true small] at run
      exact ⟨_, run, C19B.pc_branch (show At 5226 v from av) (signExtend13 96) rfl rfl⟩
    · rw [if_neg small]
      simp only [execInstrBr, cond, decide_eq_false small] at run
      exact ⟨_, run, at_step (show At 5226 v from av) (by decide)⟩
  obtain ⟨w, rw', aw⟩ := step
  exact ⟨_, (r.trans rv).trans rw', aw, x27, fun q h1 h26 h27 => by
    show v.getReg q = _; rw [vg q h1 h26 h27, G], fun c => by
    show v.getMem c = _; rw [vm]; exact M c⟩

theorem front_jump (o : Oracle) {s : MachineState} {n : Nat}
    (pc : At ((if n < 256 then 5250 else 5227) + 22) s) :
    ∃ u, Reach o s u [] ∧ At 5272 u ∧ (∀ q, u.getReg q = s.getReg q) ∧ (∀ c, u.getMem c = s.getMem c) := by
  by_cases low : n < 256
  · rw [if_pos low] at pc
    exact ⟨s, .refl _, pc, fun _ => rfl, fun _ => rfl⟩
  · rw [if_neg low] at pc
    have op : instr 5249 = some (.JAL .x0 (BitVec.ofNat 21 (4 * (5272 - 5249)))) := by decide +kernel
    obtain ⟨t, r, a, G, M, _⟩ := jal_to (o := o) 5272 pc op (by decide) (by decide)
    exact ⟨t, r, a, G, M⟩

theorem front_latch (o : Oracle) {s : MachineState} {a : Nat}
    (pc : At 5272 s) (r20 : s.getReg .x20 = bv a) :
    ∃ u, Reach o s u [] ∧ At 5221 u ∧ u.getReg .x20 = bv (a + 2) ∧
      (∀ q, q ≠ .x20 → u.getReg q = s.getReg q) ∧ (∀ c, u.getMem c = s.getMem c) := by
  let code := [Instr.ADDI .x20 .x20 2]
  obtain ⟨r, h⟩ := straight (o := o) pc (show covers 5272 code = true by decide +kernel) (by sym [code])
  have op : instr 5273 = some (.JAL .x0 (BitVec.ofNat 21 (2097152 - 4 * (5273 - 5221)))) := by
    decide +kernel
  obtain ⟨t, rt, at', G, M, _⟩ := jal_back (o := o) 5221 h op (by decide) (by decide)
  refine ⟨t, r.trans rt, at', ?_, ?_, fun c => by rw [M]; rfl⟩
  · rw [G]; sym [code, r20]
  · intro q ne; have h' := Ne.symm ne; rw [G]; sym [code, ne, h']

/-- Remaining bits of a frontier field. -/
def remBits (n : Nat) : Nat := if n < 256 then 46 else 39

theorem front_code (n : Nat) :
    covers (if n < 256 then 5250 else 5227) (fieldPart .x27 (remBits n)) = true := by
  unfold remBits; split
  · decide +kernel
  · decide +kernel

/-- One frontier entry: read node `n`, fill its cap slot with a `192 + remBits n`-bit field. -/
theorem front_step (o : Oracle) {s : MachineState} {a b A Q n : Nat} (pc : At 5221 s)
    (r20 : s.getReg .x20 = bv a) (r21 : s.getReg .x21 = bv b) (lt : a < b) (hb : b ≤ 10240) (al2 : a % 2 = 0)
    (r9 : s.getReg .x9 = bv 16384) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (hn : (s.getHalfword (bv a)).toNat = n) (hn5 : n < 1024)
    (aA : A % 8 = 0) (lA : 49152 ≤ A) (hA : A + 32 ≤ 68719476736)
    (lQ : 49152 * 8 ≤ Q) (hQ : 8 * (Q / 64) + 16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At 5221 t ∧ t.getReg .x20 = bv (a + 2) ∧ t.getReg .x15 = bv (A + 24) ∧
      t.getReg .x22 = bv (8 * ((Q + remBits n) / 64)) ∧ t.getReg .x23 = bv ((Q + remBits n) % 64) ∧
      (∀ q, FKept q → t.getReg q = s.getReg q) ∧ nw t (16384 + 32 * n) 4 < 2 ^ 238 ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) := by
  obtain ⟨u, R1, A1, y27, G1, M1⟩ := queue_run o pc r20 r21 lt (by omega) (by omega) al2 r9 hn hn5
  have code := front_code n
  rw [fieldPart, List.append_assoc, List.append_assoc] at code
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have hr : remBits n < 64 := by unfold remBits; split <;> omega
  have hr1 : 1 ≤ remBits n := by unfold remBits; split <;> omega
  have hu : Q % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨v, R2, A2, x⟩ := start_field o A1 c1 (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r15)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r22)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r23) y27 hu hr
    (by omega) (by omega) aA lA hA (by omega) (by omega) (by omega)
  have mb : v.getMem (bv (8 * (Q / 64))) = u.getMem (bv (8 * (Q / 64))) :=
    x.mem _ (by omega) (by omega) (by omega)
  obtain ⟨w, R3, A3, y⟩ := field_end o A2 c2 (by rw [mb]; exact x.x1) x.x2 x.x3 x.x22 x.x23 x.x27 hu hr hr1
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z, R4, A4, G4, M4⟩ := front_jump (n := n) o (by
    have : (if n < 256 then 5250 else 5227) + 11 + 11 = (if n < 256 then 5250 else 5227) + 22 := by omega
    rw [← this]; exact A3)
  have z20 : z.getReg .x20 = bv a := by
    rw [G4, y.regs _ (by unfold FPKept; decide), x.regs _ (by unfold FPKept; decide),
      G1 _ (by decide) (by decide) (by decide)]; exact r20
  obtain ⟨t, R5, A5, t20, G5, M5⟩ := front_latch o A4 z20
  have tw : ∀ c, t.getMem c = w.getMem c := fun c => by rw [M5, M4]
  have tr : ∀ q, q ≠ .x20 → t.getReg q = w.getReg q := fun q h => by rw [G5 q h, G4]
  refine ⟨t, R1.trans (R2.trans (R3.trans (R4.trans R5))), A5, t20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tr _ (by decide), y.x15, x.x15]
  · rw [tr _ (by decide), y.x22]; congr 1; omega
  · rw [tr _ (by decide), y.x23]; congr 1; omega
  · rintro q ⟨k, h20, h26, h27⟩
    rw [tr q h20, y.regs q k, x.regs q k, G1 q (k.1) h26 h27]
  · rw [nw_four, tw, tw, tw, tw]
    have w0 : w.getMem (bv (16384 + 32 * n)) = v.getMem (bv (16384 + 32 * n)) :=
      y.mem _ (by omega) (by omega) (by omega)
    have w1 : w.getMem (bv (16384 + 32 * n + 8)) = v.getMem (bv (16384 + 32 * n + 8)) :=
      y.mem _ (by omega) (by omega) (by omega)
    have w2 : w.getMem (bv (16384 + 32 * n + 16)) = v.getMem (bv (16384 + 32 * n + 16)) :=
      y.mem _ (by omega) (by omega) (by omega)
    have tp := y.top
    have a0 := (w.getMem (bv (16384 + 32 * n))).isLt
    have a1 := (w.getMem (bv (16384 + 32 * n + 8))).isLt
    have a2 := (w.getMem (bv (16384 + 32 * n + 16))).isLt
    have a3 : (w.getMem (bv (16384 + 32 * n + 24))).toNat < 2 ^ 46 := by
      rw [tp]; unfold window2
      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by
        unfold remBits; split <;> omega))
    simp only [BitVec.toNat] at a0 a1 a2
    norm_num at a0 a1 a2 a3 ⊢
    omega
  · intro c al hc out
    rw [tw, y.mem c al hc (by omega), x.mem c al hc (by omega), M1]

end C20C
