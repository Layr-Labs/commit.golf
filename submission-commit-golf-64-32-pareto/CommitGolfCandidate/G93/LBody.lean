import CommitGolfCandidate.G93.TLoop

/-! # P93 permutation cap: generic window body with zero padding (T_21, U_k, root). -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild capConst w64)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def zeroCode : List Nat → List Instr
  | [] => []
  | b :: bs => .SD .x0 .x0 (BitVec.ofNat 12 b) :: zeroCode bs

theorem zeroCode_length (bs : List Nat) : (zeroCode bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [zeroCode, ih]

theorem zeros_run {o : Oracle} :
    ∀ (bs : List Nat) {s : MachineState} {p : Nat}, At p s → covers p (zeroCode bs) = true →
    (∀ b ∈ bs, b < 2048 ∧ b % 8 = 0) →
    ∃ t, Reach o s t [] ∧ At (p + bs.length) t ∧ (∀ r, t.getReg r = s.getReg r) ∧
      (∀ b ∈ bs, t.getMem (bv b) = 0) ∧
      (∀ c, c < W64 → c ∉ bs → t.getMem (bv c) = s.getMem (bv c)) := by
  intro bs
  induction bs with
  | nil =>
    intro s p pc _ _
    exact ⟨s, .refl _, by simpa using pc, fun _ => rfl, fun _ h => absurd h (by simp), fun _ _ _ => rfl⟩
  | cons b bs ih =>
    intro s p pc code off
    obtain ⟨ob, al⟩ := off b (by simp)
    have c1 : covers p ([Instr.SD .x0 .x0 (BitVec.ofNat 12 b)] ++ zeroCode bs) = true := code
    obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp c1
    have eb := se12 b ob
    have s0 : s.getReg .x0 = bv 0 := rfl
    let l := [Instr.SD .x0 .x0 (BitVec.ofNat 12 b)]
    obtain ⟨r1, a1⟩ := straight (o := o) pc c1 (by sym [l, eb, s0])
    obtain ⟨t, rt, at', gt, zt, mt⟩ := ih (s := seq s l) (p := p + 1) a1 (by simpa using c2)
      (fun x hx => off x (by simp [hx]))
    refine ⟨t, r1.trans rt, by rw [List.length_cons, show p + (bs.length + 1) = p + 1 + bs.length by ring]; exact at',
      fun r => by rw [gt r]; rfl, ?_, ?_⟩
    · intro x hx
      by_cases e : x ∈ bs
      · exact zt x e
      · have : x = b := by simpa [e] using hx
        subst this
        rw [mt x (by omega) e]
        sym [l, eb, s0]; rw [Nat.zero_add, getMem_setMem_bv_eq]
    · intro c hc nm
      have ne : c ≠ b := fun h => nm (by simp [h])
      rw [mt c hc (fun h => nm (by simp [h]))]
      sym [l, eb, s0, ne]

def lSrc (off0 nc : Nat) : List (Nat × Nat) := (List.range (4 * nc)).map (fun i => (off0 + 8 * i, 8 * i))
def lZero (nc : Nat) : List Nat := (List.range (20 - 4 * nc)).map (fun i => 8 * (4 * nc + i)) ++ [160, 176, 192, 184]
def lConst (lv : Nat) : List Instr :=
  [.ADDI .x1 .x0 (BitVec.ofNat 12 lv), .SLLI .x1 .x1 48, .SD .x0 .x1 168, .ADDI .x10 .x0 0, .ADDI .x12 .x0 256]
def lOut (D : Nat) : List (Nat × Nat) := (List.range 4).map (fun m => (256 + 8 * m, 32 * D + 8 * m))
def lBody (ra : Reg) (off0 nc lv D : Nat) : List Instr :=
  pairCode ra .x0 (lSrc off0 nc) ++ zeroCode (lZero nc) ++ lConst lv ++ [.ECALL] ++ pairCode .x0 .x9 (lOut D)

/-- Children `N0, …, N0 + nc - 1`. -/
def lcs (s : MachineState) (N0 nc : Nat) : List (BitVec 256) := (List.range nc).map (fun k => value s (N0 + k))

theorem lcs_child (s : MachineState) (N0 nc k : Nat) :
    (capChild (lcs s N0 nc) k).toNat = if k < nc then nw s (addr (N0 + k)) 4 else 0 := by
  unfold capChild lcs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < nc
  · rw [List.getElem?_range hk, if_pos hk]
    simp only [Option.map_some, Option.getD_some]
    unfold value
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nw_lt s _ 4)]
  · rw [List.getElem?_eq_none (by simp; omega), if_neg hk]
    rfl

theorem lbody_run (o : Oracle) {s : MachineState} {p : Nat} {ra : Reg} {A off0 nc level D N0 : Nat}
    (hnc : nc ≤ 5) (hl : 1 ≤ level ∧ level ≤ 3) (pc : At p s)
    (code : covers p (lBody ra off0 nc (2 ^ (level - 1)) D) = true)
    (n1 : ra ≠ .x1) (rA : s.getReg ra = bv A) (hsrc : A + off0 = addr N0) (alA : A % 8 = 0) (al0 : off0 % 8 = 0)
    (mA : A + 2048 ≤ 68719476736) (ho : off0 + 160 ≤ 2048) (lo : 456 ≤ addr N0) (hN : N0 + 5 ≤ 1024)
    (hD : D < 60) (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (p + (4 * nc + 38)) t ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ addr D ∨ addr D + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      ∃ y, PublicRow.permutation (capWindow level (lcs s N0 nc)) y ∈ L ∧ value t D = C18.capTop y := by
  unfold lBody at code
  obtain ⟨cABCD, cE⟩ := (covers_append _ _ _).mp code
  obtain ⟨cABC, cD⟩ := (covers_append _ _ _).mp cABCD
  obtain ⟨cAB, cC⟩ := (covers_append _ _ _).mp cABC
  obtain ⟨cA, cB⟩ := (covers_append _ _ _).mp cAB
  have lS : (lSrc off0 nc).length = 4 * nc := by simp [lSrc]
  have lZ : (lZero nc).length = 24 - 4 * nc := by simp [lZero]; omega
  have e1 : (pairCode ra .x0 (lSrc off0 nc)).length = 8 * nc := by rw [pairCode_length, lS]; ring
  have e2 : (pairCode ra .x0 (lSrc off0 nc) ++ zeroCode (lZero nc)).length = 4 * nc + 24 := by
    rw [List.length_append, e1, zeroCode_length, lZ]; omega
  have e3 : (pairCode ra .x0 (lSrc off0 nc) ++ zeroCode (lZero nc) ++ lConst (2 ^ (level - 1))).length = 4 * nc + 29 := by
    rw [List.length_append, e2]; rfl
  have e4 : (pairCode ra .x0 (lSrc off0 nc) ++ zeroCode (lZero nc) ++ lConst (2 ^ (level - 1)) ++ [Instr.ECALL]).length =
      4 * nc + 30 := by rw [List.length_append, e3]; rfl
  rw [e1] at cB
  rw [e2] at cC
  rw [e3] at cD
  rw [e4] at cE
  -- A: children words
  have srcOff : ∀ ab ∈ lSrc off0 nc, ab.1 < 2048 ∧ ab.2 < 2048 ∧ ab.1 % 8 = 0 ∧ ab.2 % 8 = 0 := by
    intro ab h; simp only [lSrc, List.mem_map, List.mem_range] at h; obtain ⟨i, hi, rfl⟩ := h; simp; omega
  have srcNd : ((lSrc off0 nc).map Prod.snd).Nodup := by
    unfold lSrc; rw [List.map_map]
    apply List.Nodup.map_on _ List.nodup_range
    intro a _ b _ e; simp only [Function.comp] at e; omega
  obtain ⟨u, ru, au, gu, wu, mu⟩ := pairs_run (o := o) (ra := ra) (rb := .x0) (A := A) (B := 0)
    n1 (by decide) alA (by decide) mA (by decide) (lSrc off0 nc) pc cA rA rfl srcOff srcNd
    (fun ab hab cd hcd => by
      simp only [lSrc, List.mem_map, List.mem_range] at hab hcd
      obtain ⟨i, hi, rfl⟩ := hab; obtain ⟨i', hi', rfl⟩ := hcd; simp; omega)
  rw [lS] at au
  -- B: zero padding
  have zOff : ∀ b ∈ lZero nc, b < 2048 ∧ b % 8 = 0 := by
    intro b h; simp only [lZero, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with ⟨i, hi, rfl⟩ | h | h | h | h <;> omega
  obtain ⟨z, rz, az, gz, zz, mz⟩ := zeros_run (o := o) (lZero nc)
    (show At (p + 2 * (4 * nc)) u from au) (by rw [show p + 2 * (4 * nc) = p + 8 * nc by ring]; exact cB) zOff
  rw [lZ] at az
  -- C: constant and call registers
  have z0 : z.getReg .x0 = bv 0 := rfl
  have elv := se12 (2 ^ (level - 1)) (by rcases hl with ⟨h1, h2⟩; interval_cases level <;> decide)
  have okC : linearOK z (lConst (2 ^ (level - 1))) := by sym [lConst, z0, elv]
  obtain ⟨rC, aC⟩ := straight (o := o) (show At (p + (4 * nc + 24)) z by
    rw [show p + (4 * nc + 24) = p + 2 * (4 * nc) + (24 - 4 * nc) by omega]; exact az) cC okC
  set w := seq z (lConst (2 ^ (level - 1))) with hw
  have wreg : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → w.getReg q = z.getReg q := by
    intro q h1 h10 h12
    have a1 := Ne.symm h1; have a10 := Ne.symm h10; have a12 := Ne.symm h12
    rw [hw]; sym [lConst, z0, elv, h1, h10, h12, a1, a10, a12]
  have w10 : w.getReg .x10 = bv 0 := by rw [hw]; sym [lConst, z0, elv]
  have w12 : w.getReg .x12 = bv 256 := by rw [hw]; sym [lConst, z0, elv]
  have w168 : (w.getMem (bv 168)).toNat = (capConst level).toNat := by
    rw [hw]; sym [lConst, z0, elv]
    rcases hl with ⟨h1, h2⟩; interval_cases level <;> decide
  have wmem : ∀ c, c < W64 → c ≠ 168 → w.getMem (bv c) = z.getMem (bv c) := by
    intro c hc ne; rw [hw]; sym [lConst, z0, elv, ne]
  rw [show (lConst (2 ^ (level - 1))).length = 5 from rfl] at aC
  -- D: the permutation call
  have kz : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → w.getReg q = s.getReg q := by
    intro q h1 h10 h12; rw [wreg q h1 h10 h12, gz q, gu q h1]
  obtain ⟨v, rv, av, gv, ov, mv⟩ := permute_run (o := o) (a := 0) (d := 256) aC cD
    (by rw [kz _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [kz _ (by decide) (by decide) (by decide)]; exact r13)
    (by rw [kz _ (by decide) (by decide) (by decide)]; exact r11) w10 w12
    (by decide) (by decide) (by decide) (by decide)
  -- E: output copy
  have v9 : v.getReg .x9 = bv 16384 := by rw [gv, kz _ (by decide) (by decide) (by decide)]; exact r9
  have outOff : ∀ ab ∈ lOut D, ab.1 < 2048 ∧ ab.2 < 2048 ∧ ab.1 % 8 = 0 ∧ ab.2 % 8 = 0 := by
    intro ab h; simp only [lOut, List.mem_map, List.mem_range] at h; obtain ⟨m, hm, rfl⟩ := h; simp; omega
  have outNd : ((lOut D).map Prod.snd).Nodup := by
    unfold lOut; rw [List.map_map]
    apply List.Nodup.map_on _ List.nodup_range
    intro a _ b _ e; simp only [Function.comp] at e; omega
  obtain ⟨t, rt, at', gt, wt, mt⟩ := pairs_run (o := o) (ra := .x0) (rb := .x9) (A := 0) (B := 16384)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lOut D) (show At (p + (4 * nc + 30)) v by rw [show p + (4 * nc + 30) = p + (4 * nc + 29) + 1 by ring]; exact av)
    cE rfl v9 outOff outNd
    (fun ab hab cd hcd => by
      simp only [lOut, List.mem_map, List.mem_range] at hab hcd
      obtain ⟨m, _, rfl⟩ := hab; obtain ⟨m', _, rfl⟩ := hcd; simp; omega)
  have tlen : (lOut D).length = 4 := by simp [lOut]
  rw [tlen] at at'
  refine ⟨t, _, ru.trans (rz.trans (rC.trans (rv.trans rt))), by
    rw [show p + (4 * nc + 38) = p + (4 * nc + 30) + 2 * 4 by ring]; exact at', ?_, ?_, ?_⟩
  · intro q h1 h10 h12
    rw [gt q h1, gv, kz q h1 h10 h12]
  · intro c al hc lo' far
    have nt : ∀ ab ∈ lOut D, c ≠ 16384 + ab.2 := by
      intro ab hab; simp only [lOut, List.mem_map, List.mem_range] at hab
      obtain ⟨m, hm, rfl⟩ := hab; unfold addr at far; simp; omega
    have nz : c ∉ lZero nc := by
      intro h; simp only [lZero, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with ⟨i, hi, rfl⟩ | h | h | h | h <;> omega
    rw [mt c (by omega) nt, mv c al hc (Or.inr (by omega)), wmem c (by omega) (by omega), mz c (by omega) nz,
      mu c (by omega) (fun ab hab => by
        simp only [lSrc, List.mem_map, List.mem_range] at hab; obtain ⟨i, hi, rfl⟩ := hab; simp; omega)]
  · -- window words in `w`
    have wz : ∀ b ∈ lZero nc, w.getMem (bv b) = 0 := by
      intro b hb
      have : b ≠ 168 := by
        simp only [lZero, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
        rcases hb with ⟨i, hi, rfl⟩ | h | h | h | h <;> omega
      rw [wmem b (by have := zOff b hb; omega) this]; exact zz b hb
    have ws : ∀ i, i < 4 * nc → w.getMem (bv (8 * i)) = s.getMem (bv (addr N0 + 8 * i)) := by
      intro i hi
      have h1 : 8 * i ≠ 168 := by omega
      have h2 : 8 * i ∉ lZero nc := by
        intro h; simp only [lZero, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with ⟨i', hi', e⟩ | h | h | h | h <;> omega
      rw [wmem _ (by omega) h1, mz _ (by omega) h2]
      have := wu (off0 + 8 * i, 8 * i) (by simp only [lSrc, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)
      simp only [Nat.zero_add] at this
      rw [this, ← hsrc, Nat.add_assoc]
    have child : ∀ k, k < 5 → nw w (32 * k) 4 = (capChild (lcs s N0 nc) k).toNat := by
      intro k hk
      rw [lcs_child]
      by_cases hkn : k < nc
      · rw [if_pos hkn]
        apply nw_shift
        intro i hi
        have e := ws (4 * k + i) (by omega)
        rw [show 8 * (4 * k + i) = 32 * k + 8 * i by ring,
          show addr N0 + (32 * k + 8 * i) = addr (N0 + k) + 8 * i by unfold addr; ring] at e
        exact e
      · rw [if_neg hkn, nw_four]
        have z0' := wz (32 * k) (by simp only [lZero, List.mem_append, List.mem_map, List.mem_range]; left; exact ⟨4 * k - 4 * nc, by omega, by omega⟩)
        have z1 := wz (32 * k + 8) (by simp only [lZero, List.mem_append, List.mem_map, List.mem_range]; left; exact ⟨4 * k + 1 - 4 * nc, by omega, by omega⟩)
        have z2 := wz (32 * k + 16) (by simp only [lZero, List.mem_append, List.mem_map, List.mem_range]; left; exact ⟨4 * k + 2 - 4 * nc, by omega, by omega⟩)
        have z3 := wz (32 * k + 24) (by simp only [lZero, List.mem_append, List.mem_map, List.mem_range]; left; exact ⟨4 * k + 3 - 4 * nc, by omega, by omega⟩)
        rw [z0', z1, z2, z3]; rfl
    have c5 : ∀ m, (w64 (capChild (lcs s N0 nc) 5) m).toNat = 0 := by
      intro m
      have : (capChild (lcs s N0 nc) 5).toNat = 0 := by rw [lcs_child, if_neg (by omega)]
      rw [w64_toNat, this]; simp
    have hz : ∀ b, b ∈ [160, 176, 192, 184] → (w.getMem (bv b)).toNat = 0 := by
      intro b hb; rw [wz b (by simp only [lZero, List.mem_append]; right; exact hb)]; rfl
    have hpin : pin w 0 = capWindow level (lcs s N0 nc) :=
      window_pin (child 0 (by decide)) (child 1 (by decide)) (child 2 (by decide)) (child 3 (by decide))
        (child 4 (by decide)) (by rw [c5, hz 160 (by simp)]) w168 (by rw [c5, hz 176 (by simp)])
        (by rw [c5, hz 184 (by simp)]) (by rw [c5, hz 192 (by simp)])
    refine ⟨o.permutation (pin w 0), by rw [← hpin]; simp, ?_⟩
    unfold value
    apply out_top
    intro m hm
    have hm' : (256 + 8 * m, 32 * D + 8 * m) ∈ lOut D := by
      simp only [lOut, List.mem_map, List.mem_range]; exact ⟨m, hm, rfl⟩
    have e := wt _ hm'
    rw [show addr D + 8 * m = 16384 + (32 * D + 8 * m) by unfold addr; ring, e]
    simp only [Nat.zero_add]
    exact ov m (by omega)

end G93
