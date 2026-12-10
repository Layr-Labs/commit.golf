import CommitGolfCandidate.C8Unit

/-! # C8: the record loop of the opener (words 4637–4974)

For each sorted position `p` (index `j`): one inverse-permutation call on the stored reply of `p`,
the salt and level-0 sibling (from the stored permutation replies), the level-1 sibling, the 14
hardened level units, and the loop tail. `rec_loop` runs every remaining position: `286·d − 1`
cycles plus 6 per completed section-B word, exactly `d` calls, ending at word 4975 with `RE`. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC)

set_option autoImplicit false

/-! ### The level table -/

def lvTab : List (Nat × Nat × Nat) :=
  [(2, 80, 48), (3, 104, 48), (4, 128, 48), (5, 152, 48), (6, 176, 46), (7, 200, 46), (8, 224, 46),
   (9, 248, 43), (10, 272, 41), (11, 296, 40), (12, 320, 39), (13, 344, 39), (14, 368, 39), (15, 392, 39)]

def lvCode : List (Nat × Nat × Nat) → List Instr
  | [] => []
  | (l, o, r) :: t => lvU l o r ++ lvCode t

def wsum : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, r) :: t => r + wsum t

theorem wsum_tab : wsum lvTab = 610 := rfl

theorem lvTab_ok : ∀ e ∈ lvTab, e.1 < 64 ∧ e.2.1 + 16 < 2048 ∧ e.2.1 % 8 = 0 ∧ e.2.2 < 64 := by decide

/-- **The level units** of one record, for every heap content. -/
theorem levels_run (ans : Ans) (cs : Coins) {p J B L : Nat} (hp : p < 2 ^ 24) (hJ1 : TDw + 2 ^ 27 ≤ J)
    (hJ2 : 8 * J + 2048 ≤ 2 ^ 36) (hL1 : L ≤ J) (hL2 : 8 * L ≤ B) (hB8 : B % 8 = 0) :
    ∀ (t : List (Nat × Nat × Nat)) (w s : Nat) (st : MachineState) (a : AS),
    (∀ e ∈ t, e.1 < 64 ∧ e.2.1 + 16 < 2048 ∧ e.2.1 % 8 = 0 ∧ e.2.2 < 64) →
    OCodeAt w (lvCode t) → w + 21 * t.length + 1 ≤ 5012 → B + 8 * ((s + wsum t) / 64) + 8 ≤ 2 ^ 36 →
    Sim st a → st.pc.toNat = 4096 + 4 * w →
    a.get .x8 = BitVec.ofNat 64 (8 * TDw) → a.get .x17 = BitVec.ofNat 64 (16777216 + p) →
    a.get .x21 = BitVec.ofNat 64 (8 * J) → BA B s a →
    ORuns ⟨st, ans, cs⟩ (fun c' cy k => k = 0 ∧ cy = 15 * t.length + 6 * ((s + wsum t) / 64 - s / 64) ∧
      c'.ans = ans ∧ c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * (w + 21 * t.length) ∧
      BA B (s + wsum t) a' ∧ (∀ g, g ∉ uRegs → a'.get g = a.get g) ∧ (∀ X, X < L → a'.m X = a.m X))
  | [], w, s, st, a, _, _, _, _, hs, hpc, _, _, _, ba =>
    ORuns.refl ⟨rfl, by simp [wsum], rfl, rfl, a, hs, by simpa using hpc, by simpa [wsum] using ba,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | (l, o, r) :: t, w, s, st, a, ht, hc, hw, hb, hs, hpc, x8, x17, x21, ba => by
    obtain ⟨h1, h2, h3, h4⟩ := ht (l, o, r) (List.mem_cons_self ..)
    change l < 64 at h1
    change o + 16 < 2048 at h2
    change o % 8 = 0 at h3
    change r < 64 at h4
    have hcU : OCodeAt w (lvU l o r) := (show OCodeAt w (lvU l o r ++ lvCode t) from hc).left
    have hcT : OCodeAt (w + 21) (lvCode t) := (show OCodeAt w (lvU l o r ++ lvCode t) from hc).right
    have hwl : (((l, o, r) :: t) : List (Nat × Nat × Nat)).length = t.length + 1 := rfl
    have hws : wsum ((l, o, r) :: t) = r + wsum t := rfl
    rw [hwl] at hw
    rw [hws] at hb
    refine (unit_run (R := fun c' cy k => k = 0 ∧ cy = 15 + (if s % 64 + r < 64 then 0 else 6) ∧ c'.ans = ans ∧
        c'.cs = cs ∧ ∃ a', Sim c'.st a' ∧ c'.st.pc.toNat = 4096 + 4 * (w + 21) ∧ BA B (s + r) a' ∧
        (∀ g, g ∉ uRegs → a'.get g = a.get g) ∧ (∀ X, X < L → a'.m X = a.m X))
      hcU (by omega) h1 h2 h3 h4 hs hpc hp x8 x17 x21 ba hJ1 hJ2 hL1 hL2 hB8 (by omega)
      (fun st' a' hs' hpc' ba' fo' fm' cy k hcy hk => ⟨hk, hcy, rfl, rfl, a', hs', hpc', ba', fo', fm'⟩)).bind ?_
    rintro ⟨st1, ans1, cs1⟩ cy1 k1 ⟨hk1, hcy1, ha1, hcs1, a1, hs1, hpc1, ba1, fo1, fm1⟩
    change ans1 = ans at ha1
    change cs1 = cs at hcs1
    subst ha1 hcs1
    have IH := levels_run ans1 cs1 hp hJ1 hJ2 hL1 hL2 hB8 t (w + 21) (s + r) st1 a1
      (fun e he => ht e (List.mem_cons_of_mem _ he)) hcT (by omega) (by simpa only [Nat.add_assoc] using hb) hs1 hpc1
      ((fo1 .x8 (by decide)).trans x8) ((fo1 .x17 (by decide)).trans x17) ((fo1 .x21 (by decide)).trans x21) ba1
    refine IH.mono ?_
    rintro c' cy k ⟨hk, hcy, ha, hcs, a', hs', hpc', ba', fo', fm'⟩
    refine ⟨by omega, ?_, ha, hcs, a', hs', by rw [hpc', hwl]; ring, by rw [hws, ← Nat.add_assoc]; exact ba',
      fun g hg => (fo' g hg).trans (fo1 g hg), fun X hX => (fm' X hX).trans (fm1 X hX)⟩
    rw [hcy, hcy1, hwl, hws]
    split <;> omega

end CommitGolfCandidate.C8
