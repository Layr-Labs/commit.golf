import CommitGolfCandidate.C20P.Loop
import CommitGolfCandidate.C20P.Edges
import CommitGolfCandidate.C20P.Code

/-! # C20-P. DFS 7122..15301, jump, scan tail 4371..4390, length branch 4391..4396. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem at_back {s : MachineState} {p d q : Nat} (pc : At p s) (hq : q + d = p) (hp : p < 15367) (h0 : 0 < d)
    (w : Word) (hw : w = bv (W64 - 4 * d)) : At q (s.setPC (s.pc + w)) := by
  unfold At C19B.At at *
  change (s.pc + w).toNat = _
  rw [hw, BitVec.toNat_add, pc, bv_toNat (by omega), two64]
  omega

theorem jal_eq (s : MachineState) (k : BitVec 21) :
    execInstrBr s (.JAL .x0 k) = s.setPC (s.pc + signExtend21 k) := rfl

theorem edges_code : covers 7122 (edges.flatMap edgeCode) = true := by
  simp only [edges, List.flatMap_append, covers_append, List.length_append, edges0_len, edges1_len,
    edges2_len, Nat.reduceAdd, edges0_code, edges1_code, edges2_code, edges3_code, true_and]
theorem edges_code_len : (edges.flatMap edgeCode).length = 8179 := by
  simp only [edges, List.flatMap_append, List.length_append, edges0_len, edges1_len,
    edges2_len, edges3_len]

theorem DInv.setPC {M u : MachineState} {f g : Nat} {L : List Nat} (hu : DInv M f g L u) (w : Word) :
    DInv M f g L (u.setPC w) := by
  have mv : (u.setPC w).mem = u.mem := mem_setPC _ _
  exact ⟨by rw [MachineState.getReg_setPC]; exact hu.x21, by rw [MachineState.getReg_setPC]; exact hu.x26,
    by rw [MachineState.getReg_setPC]; exact hu.x6, hu.len,
    fun t ht => by rw [halfword_congr mv]; exact hu.ids t ht,
    fun y hy hr => by rw [byte_congr mv]; exact hu.frame y hy hr,
    fun r a b c d e f => by rw [MachineState.getReg_setPC]; exact hu.keep r a b c d e f,
    by rw [MachineState.getReg_setPC]; exact hu.x27⟩

set_option maxHeartbeats 4000000 in
theorem edges_k2 : ∀ e ∈ edges, (e.2.2 = 2 ↔ 256 ≤ e.2.1) := by decide +kernel

theorem dinv_start (M : MachineState) (x21 : M.getReg .x21 = bv 8192) (x26 : M.getReg .x26 = bv 0)
    (x6 : M.getReg .x6 = bv 0) (x27 : M.getReg .x27 = bv 0) : DInv M 0 0 [] M :=
  ⟨x21, x26, x6, rfl, fun t ht => absurd ht (by omega), fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, x27⟩

theorem dfs_run {o : Oracle} {M : MachineState} (pc : At 7122 M)
    (x21 : M.getReg .x21 = bv 8192) (x26 : M.getReg .x26 = bv 0) (x6 : M.getReg .x6 = bv 0)
    (x27 : M.getReg .x27 = bv 0) (bits : ∀ n, n < 1024 → Bit (flagOf M n)) :
    ∃ t, Reach o M t [] ∧ At 4371 t ∧
      DInv M (0 + (emitted M edges).length) (0 + gcount M edges) ([] ++ emitted M edges) t := by
  obtain ⟨u, ru, au, hu⟩ := run_edges (o := o) edges
    (fun e he => ⟨(edges_ok e he).1, (edges_ok e he).2.2.1⟩) bits edges_k2 7122 0 0 [] M pc edges_code
    (dinv_start M x21 x26 x6 x27) (by rw [edges_length]; decide)
  rw [edges_code_len] at au
  have rv : Reach o u (u.setPC (u.pc + signExtend21 2053432)) [] := by
    rw [← jal_eq u 2053432]
    exact one_step (o := o) (show At 15301 u from au)
      i15301
      (fun h => by cases h) (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have av : At 4371 (u.setPC (u.pc + signExtend21 2053432)) :=
    at_back (p := 15301) (d := 10930) (q := 4371) au rfl (by omega) (by omega) _ (by decide +kernel)
  exact ⟨_, ru.trans rv, av, DInv.setPC hu _⟩

end C20P
