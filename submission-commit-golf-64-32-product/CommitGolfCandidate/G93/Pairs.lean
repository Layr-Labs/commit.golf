import CommitGolfCandidate.G93.Window

/-! # Straight-line word copies `ld x1,a(ra); sd x1,b(rb)` (generic, by induction). -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def pairCode (ra rb : Reg) : List (Nat × Nat) → List Instr
  | [] => []
  | (a, b) :: ps => .LD .x1 ra (BitVec.ofNat 12 a) :: .SD rb .x1 (BitVec.ofNat 12 b) :: pairCode ra rb ps

theorem pairCode_cons (ra rb : Reg) (a b : Nat) (ps : List (Nat × Nat)) :
    pairCode ra rb ((a, b) :: ps) = [.LD .x1 ra (BitVec.ofNat 12 a), .SD rb .x1 (BitVec.ofNat 12 b)] ++ pairCode ra rb ps := rfl

theorem pairCode_length (ra rb : Reg) (ps : List (Nat × Nat)) : (pairCode ra rb ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons ab ps ih => obtain ⟨a, b⟩ := ab; simp [pairCode, ih]; ring

theorem pair_run {o : Oracle} {s : MachineState} {p A B a b : Nat} {ra rb : Reg} (pc : At p s)
    (code : covers p [.LD .x1 ra (BitVec.ofNat 12 a), .SD rb .x1 (BitVec.ofNat 12 b)] = true)
    (hA : s.getReg ra = bv A) (hB : s.getReg rb = bv B) (n1a : ra ≠ .x1) (n1b : rb ≠ .x1)
    (ha : a < 2048) (hb : b < 2048) (al : (A + a) % 8 = 0) (bl : (B + b) % 8 = 0)
    (mA : A + a + 8 ≤ 68719476736) (mB : B + b + 8 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 2) t ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧
      t.getMem (bv (B + b)) = s.getMem (bv (A + a)) ∧
      (∀ c, c < W64 → c ≠ B + b → t.getMem (bv c) = s.getMem (bv c)) := by
  have n1a' := Ne.symm n1a
  have n1b' := Ne.symm n1b
  have ea := se12 a ha
  have eb := se12 b hb
  let l := [Instr.LD .x1 ra (BitVec.ofNat 12 a), .SD rb .x1 (BitVec.ofNat 12 b)]
  have ok : linearOK s l := by sym [l, hA, hB, ea, eb]
  obtain ⟨r, at'⟩ := straight (o := o) pc code ok
  refine ⟨seq s l, r, at', ?_, ?_, ?_⟩
  · intro q h; have h' := Ne.symm h; sym [l, h, h']
  · sym [l, hA, hB, ea, eb]
  · intro c hc ne; sym [l, hA, hB, ea, eb, ne]

/-- A list of copies with distinct destinations that never overwrite a later source. -/
theorem pairs_run {o : Oracle} {ra rb : Reg} {A B : Nat} (n1a : ra ≠ .x1) (n1b : rb ≠ .x1)
    (alA : A % 8 = 0) (alB : B % 8 = 0) (mA : A + 2048 ≤ 68719476736) (mB : B + 2048 ≤ 68719476736) :
    ∀ (ps : List (Nat × Nat)) {s : MachineState} {p : Nat},
    At p s → covers p (pairCode ra rb ps) = true →
    s.getReg ra = bv A → s.getReg rb = bv B →
    (∀ ab ∈ ps, ab.1 < 2048 ∧ ab.2 < 2048 ∧ ab.1 % 8 = 0 ∧ ab.2 % 8 = 0) →
    (ps.map Prod.snd).Nodup →
    (∀ ab ∈ ps, ∀ cd ∈ ps, A + ab.1 ≠ B + cd.2) →
    ∃ t, Reach o s t [] ∧ At (p + 2 * ps.length) t ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧
      (∀ ab ∈ ps, t.getMem (bv (B + ab.2)) = s.getMem (bv (A + ab.1))) ∧
      (∀ c, c < W64 → (∀ ab ∈ ps, c ≠ B + ab.2) → t.getMem (bv c) = s.getMem (bv c)) := by
  intro ps
  induction ps with
  | nil =>
    intro s p pc _ _ _ _ _ _
    exact ⟨s, .refl _, by simpa using pc, fun _ _ => rfl, fun _ h => absurd h (by simp), fun _ _ _ => rfl⟩
  | cons ab ps ih =>
    obtain ⟨a, b⟩ := ab
    intro s p pc code hA hB off nd dj
    rw [pairCode_cons] at code
    obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
    obtain ⟨oa, ob, oal, obl⟩ := off (a, b) (by simp)
    obtain ⟨u, ru, au, gu, wu, mu⟩ := pair_run (o := o) pc c1 hA hB n1a n1b oa ob (by omega) (by omega)
      (by omega) (by omega)
    have nd' : (ps.map Prod.snd).Nodup := (List.nodup_cons.mp nd).2
    have nb : ∀ cd ∈ ps, cd.2 ≠ b := by
      intro cd hcd e
      have := (List.nodup_cons.mp nd).1
      exact this (List.mem_map.mpr ⟨cd, hcd, e⟩)
    obtain ⟨t, rt, at', gt, wt, mt⟩ := ih (s := u) (p := p + 2) au (by simpa using c2)
      (by rw [gu _ n1a]; exact hA) (by rw [gu _ n1b]; exact hB)
      (fun cd h => off cd (by simp [h])) nd' (fun x hx y hy => dj x (by simp [hx]) y (by simp [hy]))
    refine ⟨t, ru.trans rt, by rw [List.length_cons]; rw [show p + 2 * (ps.length + 1) = p + 2 + 2 * ps.length by ring]; exact at', fun q h => by rw [gt q h, gu q h], ?_, ?_⟩
    · intro cd hcd
      rcases List.mem_cons.mp hcd with e | e
      · subst e
        rw [mt _ (by omega) (fun x hx => by have := nb x hx; omega)]
        exact wu
      · rw [wt cd e]
        exact mu _ (by have := off cd (by simp [e]); omega) (dj cd (by simp [e]) (a, b) (by simp))
    · intro c hc far
      rw [mt c hc (fun x hx => far x (by simp [hx])), mu c hc (far (a, b) (by simp))]

end G93
