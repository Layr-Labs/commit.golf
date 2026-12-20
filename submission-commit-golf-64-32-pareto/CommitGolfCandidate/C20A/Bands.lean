import CommitGolfCandidate.C20A.UpperStep
import CommitGolfCandidate.C20A.HighCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048
attribute [local irreducible] rd put

structure Upper (b : Ctx) (tree : Tree) : Prop where
  all : ∀ n, 0 < n → n < 262144 → tree n = pairHash b tree n

variable {b : Ctx} {tree : Tree} {a e z : Site} {m tot c : Nat}

theorem bandEnd {msg : MessageAt} {P : Inv} {n : Nat}
    (v : Way b 0 a z c P (Layer b msg tree n n)) :
    Way b 0 a z c P (Band b msg tree n) :=
  fun s hs q pre c' tail => v s hs q pre c' (fun m j hm post => tail m j hm post.close)

theorem softBand (law : Upper b tree) (msg : MessageAt) (u m tot : Nat)
    (hm : u * (m + 1) = tot) (hn : tot ≤ 131072)
    (enter' : Connects 0 a e 5 [])
    (loop : Repeats 0 m e z c (batchOps u (softOps tot) u)) :
    Way b 0 a z (5 + (m + 1) * c) (Band b msg tree (2 * tot)) (Band b msg tree tot) := by
  apply bandEnd
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree tot)).join
  have eq : Layer b msg tree tot tot = Layer b msg tree tot (u * (m + 1)) := by rw [hm]
  rw [eq]
  apply loop b 0 le_rfl (fun i => Layer b msg tree tot (u * i))
  intro i hi
  rw [Nat.mul_succ]
  refine batchMap (P := Layer b msg tree tot) u (fun k hk => ?_)
  have hle : u * i ≤ u * m := Nat.mul_le_mul_left u hi
  have hlt : u * i + k < tot := by rw [← hm, Nat.mul_succ]; omega
  exact softMap b msg tree hn hlt (law.all _ (by omega) (by omega))

theorem unrolledBand (law : Upper b tree) (msg : MessageAt) (tot : Nat) (hn : tot ≤ 128)
    (seg : Connects 0 a z c (flatOps tot tot)) :
    Way b 0 a z c (Band b msg tree (2 * tot)) (Band b msg tree tot) := by
  apply bandEnd
  have tr : Maps b 0 0 (flatOps tot tot) (Layer b msg tree tot 0) (Layer b msg tree tot tot) :=
    flatBatchMap b msg tree (by omega) (fun r hr => law.all _ (by omega) (by omega)) tot le_rfl
  exact seg b 0 le_rfl _ _ (fun d p => tr d (simpleStart b msg tree tot d p))

theorem highBands (law : Upper b tree) (msg : MessageAt) :
    Way b 0 header7 exitBlock 2623547 (Band b msg tree 262144) (Band b msg tree 1) := by
  have h7  := softBand law msg 128 1023 131072 rfl (by decide) check_entry7 check_loop7
  have h8  := softBand law msg 128  511  65536 rfl (by decide) check_entry8 check_loop8
  have h9  := softBand law msg 128  255  32768 rfl (by decide) check_entry9 check_loop9
  have h10 := softBand law msg 128  127  16384 rfl (by decide) check_entry10 check_loop10
  have h11 := softBand law msg 128   63   8192 rfl (by decide) check_entry11 check_loop11
  have h12 := softBand law msg 128   31   4096 rfl (by decide) check_entry12 check_loop12
  have h13 := softBand law msg 128   15   2048 rfl (by decide) check_entry13 check_loop13
  have h14 := softBand law msg 128    7   1024 rfl (by decide) check_entry14 check_loop14
  have h15 := softBand law msg 128    3    512 rfl (by decide) check_entry15 check_loop15
  have h16 := softBand law msg 128    1    256 rfl (by decide) check_entry16 check_loop16
  have h17 := unrolledBand law msg 128 (by decide) check_h17
  have h18 := unrolledBand law msg  64 (by decide) check_h18
  have h19 := unrolledBand law msg  32 (by decide) check_h19
  have h20 := unrolledBand law msg  16 (by decide) check_h20
  have h21 := unrolledBand law msg   8 (by decide) check_h21
  have h22 := unrolledBand law msg   4 (by decide) check_h22
  have h23 := unrolledBand law msg   2 (by decide) check_h23
  have h24 := unrolledBand law msg   1 (by decide) check_h24
  exact (((((h7.join h8).join (h9.join h10)).join ((h11.join h12).join (h13.join (h14.join h15)))).join (((h16.join h17).join (h18.join h19)).join ((h20.join h21).join (h22.join (h23.join h24))))))

end C20A
