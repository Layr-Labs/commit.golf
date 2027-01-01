import CommitGolfCandidate.A93.Border93
import CommitGolfCandidate.A93.HeapPar

/-! # ACC: `border93` for the honest P93 heap `heap93 o.compression o.permutation leaves`.

With `f = heap93 …` the cap equations (`hpar`, the T/U/root values and the commitment) hold by
construction; what remains are the machine-state facts that the record pass and the frontier list provide. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open C20B (fastBits slowBits proofBase slowBase)
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open G93 (flag value Succeeds)
open GradedParent.P93 (heap93 gradedHeap93 tNode uNode rootNode tChildren uChildren)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The honest P93 heap under oracle `o`. -/
abbrev hh (o : Oracle) (L : DigestTape) : Nat → Digest := heap93 o.compression o.permutation L

theorem tN_hh (o : Oracle) (L : DigestTape) (j : Nat) (hj : j < 22) : tN o (hh o L) j = hh o L (32 + j) := by
  have e : (tChildren j).map (fun c => hh o L (128 + c)) =
      (tChildren j).map (fun c => gradedHeap93 o.compression L (128 + c)) :=
    List.map_congr_left (fun c _ => GradedParent.P93.heap93_high _ _ _ _ (by omega))
  unfold tN
  rw [e, hh, GradedParent.P93.heap93_t _ _ _ _ hj]
  rfl

theorem uN_hh (o : Oracle) (L : DigestTape) (k : Nat) (hk : k < 5) : uN o (hh o L) k = hh o L (16 + k) := by
  have e : (uChildren k).map (tN o (hh o L)) =
      (uChildren k).map (tNode o.compression o.permutation L) := by
    apply List.map_congr_left
    intro j hj
    have : j < 22 := by
      unfold uChildren at hj; simp only [List.mem_filter, decide_eq_true_eq] at hj; exact hj.2
    rw [tN_hh o L j this, hh, GradedParent.P93.heap93_t _ _ _ _ this]
  unfold uN
  rw [e, hh, GradedParent.P93.heap93_u _ _ _ _ hk]
  rfl

theorem rN_hh (o : Oracle) (L : DigestTape) : rN o (hh o L) = hh o L 1 := by
  have e : (List.range 5).map (uN o (hh o L)) =
      (List.range 5).map (uNode o.compression o.permutation L) := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [uN_hh o L k hk, hh, GradedParent.P93.heap93_u _ _ _ _ hk]
  unfold rN
  rw [e, hh, GradedParent.P93.heap93_root]
  rfl

theorem par_hh (o : Oracle) (L : DigestTape) (k : Nat) (lo : 128 ≤ k) (hi : k < 512) :
    (hh o L k).toNat = par o k (hh o L (2 * k)).toNat (hh o L (2 * k + 1)).toNat := by
  simp only [hh, GradedParent.P93.heap93_high _ _ _ _ (show 128 ≤ k by omega),
    GradedParent.P93.heap93_high _ _ _ _ (show 128 ≤ 2 * k by omega),
    GradedParent.P93.heap93_high _ _ _ _ (show 128 ≤ 2 * k + 1 by omega)]
  unfold par
  split
  · exact (parL_heap o L lo (by omega)).symm
  · exact (parA_heap o L (by omega) hi).symm

/-- **Honest P93 check from the frontier reader on** (pc 5223), for the honest heap. -/
theorem border93_honest (o : Oracle) (L : DigestTape) (ns : List Nat) {s : MachineState} {a A Q : Nat}
    (pc : At 5223 s)
    (r20 : s.getReg .x20 = bv a) (r21 : s.getReg .x21 = bv (a + 2 * ns.length)) (al : a % 2 = 0)
    (hb : a + 2 * ns.length ≤ 10240)
    (r5 : s.getReg .x5 = 0) (r8 : s.getReg .x8 = bv 4294971392) (r9 : s.getReg .x9 = bv 16384)
    (r15 : s.getReg .x15 = bv A) (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (q : C20B.Queue s a ns) (hn : ∀ n ∈ ns, n < 1024)
    (dec : C20E.Decoder s A Q (frontFields (hh o L) ns))
    (sm : ∀ n ∈ ns, 128 ≤ n → w2Bound (hh o L n).toNat (remBits n))
    (small : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → w2Bound (nw s (16384 + 32 * k) 4) 46)
    (pad : PadOK s)
    (hsup : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → Need s k → (flag s k = 0 ∨ 512 ≤ k) →
      W s k = (hh o L k).toNat)
    (hT : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → 32 + j ∈ ns)
    (hU : ∀ k, k < 5 → flag s (16 + k) = 0 → 16 + k ∈ ns)
    (cm : nw s 4294971392 4 = (hh o L 1).toNat) : Succeeds o s := by
  have hp : ∀ k, 128 ≤ k → k < 512 → flag s k ≠ 0 →
      (hh o L k).toNat = par o k (hh o L (2 * k)).toNat (hh o L (2 * k + 1)).toNat :=
    fun k lo hi _ => par_hh o L k lo hi
  have ht : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 →
      32 + j ∈ ns ∧ hh o L (32 + j) = tN o (hh o L) j :=
    fun j hj z fu => ⟨hT j hj z fu, (tN_hh o L j hj).symm⟩
  have hu : ∀ k, k < 5 → flag s (16 + k) = 0 → 16 + k ∈ ns ∧ hh o L (16 + k) = uN o (hh o L) k :=
    fun k hk z => ⟨hU k hk z, (uN_hh o L k hk).symm⟩
  have hc : nw s 4294971392 4 = (rN o (hh o L)).toNat := by rw [rN_hh]; exact cm
  exact border93 o (hh o L) ns pc r20 r21 al hb r5 r8 r9 r15 r22 r23 q hn dec sm small pad hsup hp ht hu hc

end A93
