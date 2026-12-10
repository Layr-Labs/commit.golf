import CommitGolfCandidate.C9CCommit
import CommitGolfCandidate.C9HLower
import CommitGolfCandidate.C7Keys

/-! # C9 premise 5 (H1): the commit under a fixed oracle, deterministic evaluation

`Det oracle t P` says that the result of `t` with every public query answered by `oracle` (the
official `checkEvaluation`) satisfies `P`. The parent phase of the commit makes only public queries,
so under a fixed oracle it is this one state (`fixed_public_bind`).

* `Det.pure`, `Det.bind`, `Det.of_step` (every `Step` postcondition holds of the evaluated state,
  which lies in the support), `Det.and`;
* `det_cq`: the compression `ECALL` writes the compression of the 64 bytes it reads;
* key lemmas at any address (`pack_first_at`, `ChainPadA`, `pack_cont_at`, the generalised
  `C7Keys` lemmas). -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 (AS Sim W4 W4_toNat W4_congr W4_of W4_word pack8 c238_toNat ww_same ww_ne wwin_in
  wwin_out rhw3_toNat append_toNat)
open CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### Deterministic evaluation -/

def Det (oracle : Oracle) {α : Type} (t : OracleComp World α) (P : α → Prop) : Prop :=
  P (checkEvaluation oracle t).1

theorem ce_bind1 (oracle : Oracle) {α β : Type} (t : OracleComp World α) (k : α → OracleComp World β) :
    (checkEvaluation oracle (t >>= k)).1 = (checkEvaluation oracle (k (checkEvaluation oracle t).1)).1 := by
  rw [check_evaluation_bind]

theorem Det.pure (oracle : Oracle) {α : Type} {x : α} {P : α → Prop} (h : P x) : Det oracle (pure x) P := by
  unfold Det; rw [check_evaluation_pure]; exact h

theorem Det.bind {oracle : Oracle} {α β : Type} {t : OracleComp World α} {k : α → OracleComp World β}
    {P : β → Prop} (h : Det oracle t (fun u => Det oracle (k u) P)) : Det oracle (t >>= k) P := by
  unfold Det at *; rw [ce_bind1]; exact h

theorem Det.mono {oracle : Oracle} {α : Type} {t : OracleComp World α} {P Q : α → Prop}
    (h : Det oracle t P) (f : ∀ u, P u → Q u) : Det oracle t Q := f _ h

theorem Det.of_supp (oracle : Oracle) {α : Type} {t : OracleComp World α} {P : α → Prop}
    (h : ∀ u ∈ support t, P u) : Det oracle t P := h _ (check_evaluation_support oracle t)

theorem Det.of_step (oracle : Oracle) {s : MachineState} {n c q : Nat} {t : OracleComp World MachineState}
    {P : MachineState → Prop} (h : Step s n c q t P) : Det oracle t P := Det.of_supp oracle h.2

theorem Det.and {oracle : Oracle} {α : Type} {t : OracleComp World α} {P Q : α → Prop}
    (h1 : Det oracle t P) (h2 : Det oracle t Q) : Det oracle t (fun u => P u ∧ Q u) := ⟨h1, h2⟩

theorem det_query (oracle : Oracle) {α : Type} (x : BitVec COMPRESSION_INPUT_LENGTH) (k : BitVec 256 → OracleComp World α)
    (P : α → Prop) (h : Det oracle (k (oracle.compression x)) P) :
    Det oracle ((liftM (World.query (.inr (.inl x))) : OracleComp World (BitVec 256)) >>= k) P := by
  unfold Det at *
  have e := check_evaluation_public_bind oracle (.inl x) k
  erw [e]
  exact h

/-! ### The compression call -/

theorem cq_eval (oracle : Oracle) (st : MachineState) :
    (checkEvaluation oracle (cq st)).1 =
      writeBits st (st.getReg .x12) (oracle.compression (readBuffer st (st.getReg .x10).toNat 64)) := by
  unfold cq
  rw [ce_bind1]
  have e := check_evaluation_public oracle (.inl (readBuffer st (st.getReg .x10).toNat 64))
  erw [e, check_evaluation_pure]
  rfl

/-- **The compression `ECALL` under a fixed oracle**: the reply is the compression of the window it
reads. -/
theorem det_cq (oracle : Oracle) (st : MachineState) (a : AS) (src dst : Nat) (hs : Sim st a)
    (h10 : a.get .x10 = wordAddress src) (h12 : a.get .x12 = wordAddress dst)
    (bs : src + 8 ≤ 2 ^ 33) (bd : dst + 4 ≤ 2 ^ 33) :
    Det oracle (cq st) (fun u => Sim u ⟨a.r, writeWindow a.m dst
      (digestWords (oracle.compression (packWords8 (window a.m src))))⟩) := by
  unfold Det
  rw [cq_eval]
  have e10 : st.getReg .x10 = wordAddress src := (hs.1 _).trans h10
  have e12 : st.getReg .x12 = wordAddress dst := (hs.1 _).trans h12
  have srcN : (st.getReg .x10).toNat = 8 * src := by rw [e10]; exact word_address_value (by omega)
  have rd : readBuffer st (8 * src) 64 = packWords8 (window a.m src) := by
    rw [TwoPermutationPrototype.RV64.C3Leaves.c3_read_compression]
    congr 1
    funext i
    exact hs.2 _ (by have := i.isLt; omega)
  rw [srcN, rd, e12]
  refine ⟨fun r => ?_, fun w hw => ?_⟩
  · rw [writeBits_register]; exact hs.1 r
  · refine (TwoPermutationPrototype.RV64.C3Leaves.compression_write_memory st dst w _ bd hw).trans ?_
    show _ = writeWindow a.m dst _ w
    unfold writeWindow
    split
    · rfl
    · exact hs.2 w hw

/-! ### Keys at any address -/

/-- **The first key** with the tag written into the top halfword of the window at `S`. -/
theorem pack_first_at (m : Memory) (S : Nat) (T : BitVec 16) {lo hi : BitVec 256} (hlo : W4 m S = lo)
    (hhi : W4 m (S + 4) = hi) (hl : lo.toNat < 2 ^ 238) (hh : hi.toNat < 2 ^ 238) :
    packWords8 (window (writeWord m (S + 7) (replaceHalfword (m (S + 7)) 3 T)) S) =
      (T ++ ((0 : BitVec 2) ++ c238 hi)) ++ ((0 : BitVec 18) ++ c238 lo) := by
  rw [pack8]
  have e1 : W4 (writeWord m (S + 7) (replaceHalfword (m (S + 7)) 3 T)) S = lo := by
    rw [← hlo]
    apply W4_congr
    intro i hi
    exact ww_ne _ _ (by omega)
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  have w4 := W4_toNat m (S + 4)
  rw [hhi] at w4
  have e2 := W4_toNat (writeWord m (S + 7) (replaceHalfword (m (S + 7)) 3 T)) (S + 4)
  rw [ww_ne _ _ (by omega), ww_ne _ _ (by omega), ww_ne _ _ (by omega),
    show S + 4 + 3 = S + 7 by omega, ww_same, rhw3_toNat] at e2
  rw [show S + 4 + 3 = S + 7 by omega] at w4
  have h46 : (m (S + 7)).toNat < 2 ^ 48 := by
    have : 2 ^ 192 * (m (S + 7)).toNat < 2 ^ 238 := by omega
    have e : (2 : Nat) ^ 238 = 2 ^ 192 * 2 ^ 46 := by norm_num
    rw [e] at this
    have := Nat.lt_of_mul_lt_mul_left this
    exact lt_trans this (by norm_num)
  rw [Nat.mod_eq_of_lt h46] at e2
  have z2 : (0 : BitVec 2).toNat = 0 := rfl
  have z18 : (0 : BitVec 18).toNat = 0 := rfl
  simp only [append_toNat, z2, z18, Nat.mul_zero, Nat.zero_add]
  rw [e2, c238_toNat _ hh, c238_toNat _ hl, w4]
  ring

/-- The zero pad of a chain buffer at `A` (words `A+4 .. A+7`) before a hardened height. -/
def PadA (m : Memory) (A : Nat) : Prop :=
  m (A + 4) = 0#64 ∧ m (A + 5) = 0#64 ∧ m (A + 6) = 0#64 ∧ (m (A + 7)).toNat % 2 ^ 48 = 0

/-- The continuation pad of height `h` in the high half of the chain buffer at `A`. -/
def ChainPadA (m : Memory) (A : Nat) (h : H) : Prop :=
  m (A + 4) = 0#64 ∧ m (A + 5) = 0#64 ∧ m (A + 6) = 0#64 ∧ (m (A + 7)).toNat = 2 ^ 48 * (contTag h).toNat

theorem chainPadA_of {m : Memory} {A : Nat} (hp : PadA m A) (h : H) (v : BitVec 16) (hv : v = contTag h) :
    ChainPadA (writeWord m (A + 7) (replaceHalfword (m (A + 7)) 3 v)) A h := by
  subst hv
  obtain ⟨a, b, c, d⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ww_ne _ _ (by omega)]; exact a
  · rw [ww_ne _ _ (by omega)]; exact b
  · rw [ww_ne _ _ (by omega)]; exact c
  · rw [ww_same, rhw3_toNat, d, Nat.zero_add]

theorem chainPadA_congr {m m' : Memory} {A : Nat} {h : H} (hp : ChainPadA m A h)
    (e : ∀ X, A + 4 ≤ X → X < A + 8 → m' X = m X) : ChainPadA m' A h := by
  obtain ⟨a, b, c, d⟩ := hp
  exact ⟨(e _ (by omega) (by omega)).trans a, (e _ (by omega) (by omega)).trans b,
    (e _ (by omega) (by omega)).trans c, by rw [e _ (by omega) (by omega)]; exact d⟩

theorem padA_congr {m m' : Memory} {A : Nat} (hp : PadA m A)
    (e : ∀ X, A + 4 ≤ X → X < A + 8 → m' X = m X) : PadA m' A := by
  obtain ⟨a, b, c, d⟩ := hp
  exact ⟨(e _ (by omega) (by omega)).trans a, (e _ (by omega) (by omega)).trans b,
    (e _ (by omega) (by omega)).trans c, by rw [e _ (by omega) (by omega)]; exact d⟩

theorem padA_of_chain {m : Memory} {A : Nat} {h : H} (hp : ChainPadA m A h) : PadA m A := by
  obtain ⟨a, b, c, d⟩ := hp
  refine ⟨a, b, c, ?_⟩
  rw [d]
  exact Nat.mul_mod_right _ _

theorem W4_padA {m : Memory} {A : Nat} {h : H} (hp : ChainPadA m A h) : W4 m (A + 4) = pad h := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨a, b, c, d⟩ := hp
  have e := W4_toNat m (A + 4)
  rw [show A + 4 + 1 = A + 5 by omega, show A + 4 + 2 = A + 6 by omega,
    show A + 4 + 3 = A + 7 by omega] at e
  rw [e, a, b, c, d]
  unfold pad
  rw [append_toNat]
  have z : (0 : BitVec 240).toNat = 0 := rfl
  have z64 : (0#64 : Word).toNat = 0 := rfl
  rw [z, z64]
  ring

/-- **The continuation key** in the chain buffer at `A`. -/
theorem pack_cont_at {m : Memory} {A : Nat} {h : H} {y : BitVec 256} (hp : ChainPadA m A h)
    (hy : W4 m A = y) : packWords8 (window m A) = cont h y := by
  rw [pack8, hy, W4_padA hp]
  rfl

/-- `chainFrom` is the compression of the last key of the tagged chain. -/
theorem chainFrom_keyAt (C : Compression) (h : H) : ∀ (n : Nat) (r : Key),
    CommitGolfCandidate.C8.chainFrom C h n (C r) = C (keyAt C h r n) := by
  intro n
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    show CommitGolfCandidate.C8.chainFrom C h n (C (cont h (C r))) = _
    rw [ih]
    congr 1
    clear ih
    induction n with
    | zero => rfl
    | succ n ih2 => show cont h (C (keyAt C h (cont h (C r)) n)) = cont h (C (keyAt C h r (n + 1))); rw [ih2]

end CommitGolfCandidate.C9
