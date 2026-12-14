import CommitGolfCandidate.C20A.UpperStep
import CommitGolfCandidate.C20A.HighCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! The two kinds of verified upper loop, parameterized by their
actual row count, width and number of calls. -/
def reps (j : Fin 8) := if j.val=0 then 3 else if j.val=1 then 6 else if j.val=2 then 9 else 12
def width (j : Fin 8) := if j.val=0 then 235 else if j.val=1 then 233 else if j.val=2 then 232 else 231
def rowCount (j : Fin 8) := 2^(15-j.val)

structure Upper (b : Ctx) (tree : Tree) : Prop where
  soft : ∀ n, 0 < n → n < 262144 → (n < 256 ∨ 65536 ≤ n) →
    tree n = keepLow 238 (pairHash b tree n)
  hard : ∀ j : Fin 8, ∀ n, rowCount j ≤ n → n < 2*rowCount j →
    tree n = hardValue b tree (9+j.val) (reps j) (width j) n

variable {b : Ctx} {tree : Tree} {a z e : Site} {n u c h k w : Nat}

theorem bandEnd {msg : MessageAt} {P : Inv}
    (v : Way b 0 a z c P (Layer b msg tree n h n)) :
    Way b 0 a z c P (Band b msg tree n) :=
  fun s hs q pre c' tail => v s hs q pre c' (fun m j hm post => tail m j hm post.close)

theorem softBand (law : Upper b tree) (msg : MessageAt) (n : Nat)
    (hn : n+1 ≤ 131072) (ok : 2*(n+1) ≤ 256 ∨ 65536 ≤ n+1)
    (enter' : Connects 0 a e u []) (loop : Repeats 0 n e z c (softOps (n+1))) :
    Way b 0 a z (u+(n+1)*c) (Band b msg tree (2*(n+1))) (Band b msg tree (n+1)) := by
  apply bandEnd (h:=0)
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree (n+1))).join
  apply loop b 0 le_rfl (Layer b msg tree (n+1) 0)
  intro i hi
  exact softMap b msg tree hn (by omega) (law.soft _ (by omega) (by omega) (by omega))

theorem hardBand (law : Upper b tree) (msg : MessageAt) (j : Fin 8) (n : Nat)
    (hn : n+1 ≤ 131072) (size : rowCount j = n+1)
    (enter' : Connects 0 a e u (headerOps (9+j.val)))
    (loop : Repeats 0 n e z c (hardOps (n+1) (9+j.val) (reps j) (width j))) :
    Way b 0 a z (u+(n+1)*c) (Band b msg tree (2*(n+1))) (Band b msg tree (n+1)) := by
  apply bandEnd (h:=9+j.val)
  apply (enter' b 0 le_rfl _ _ (hardStart b msg tree (n+1) _ (by omega))).join
  apply loop b 0 le_rfl (Layer b msg tree (n+1) (9+j.val))
  intro i hi
  exact hardMap b msg tree hn (by omega) (by omega) (by omega)
    (by unfold reps;split_ifs <;> decide) (by unfold width;split_ifs <;> decide)
    (by unfold width;split_ifs <;> decide) (law.hard j _ (by omega) (by omega))

set_option maxHeartbeats 5000000 in
theorem highBands (law : Upper b tree) (msg : MessageAt) :
    Way b 0 header7 exitBlock 6464154 (Band b msg tree 262144) (Band b msg tree 1) := by
  have h7 := softBand law msg 131071 (by decide) (by decide) check_entry7 check_loop7
  have h8 := softBand law msg 65535 (by decide) (by decide) check_entry8 check_loop8
  have h9 := hardBand law msg 0 32767 (by decide) rfl check_entry9 check_loop9
  have h10 := hardBand law msg 1 16383 (by decide) rfl check_entry10 check_loop10
  have h11 := hardBand law msg 2 8191 (by decide) rfl check_entry11 check_loop11
  have h12 := hardBand law msg 3 4095 (by decide) rfl check_entry12 check_loop12
  have h13 := hardBand law msg 4 2047 (by decide) rfl check_entry13 check_loop13
  have h14 := hardBand law msg 5 1023 (by decide) rfl check_entry14 check_loop14
  have h15 := hardBand law msg 6 511 (by decide) rfl check_entry15 check_loop15
  have h16 := hardBand law msg 7 255 (by decide) rfl check_entry16 check_loop16
  have h17 := softBand law msg 127 (by decide) (by decide) check_entry17 check_loop17
  have h18 := softBand law msg 63 (by decide) (by decide) check_entry18 check_loop18
  have h19 := softBand law msg 31 (by decide) (by decide) check_entry19 check_loop19
  have h20 := softBand law msg 15 (by decide) (by decide) check_entry20 check_loop20
  have h21 := softBand law msg 7 (by decide) (by decide) check_entry21 check_loop21
  have h22 := softBand law msg 3 (by decide) (by decide) check_entry22 check_loop22
  have h23 := softBand law msg 1 (by decide) (by decide) check_entry23 check_loop23
  have h24 := softBand law msg 0 (by decide) (by decide) check_entry24 check_loop24
  exact ((((h7.join h8).join (h9.join h10)).join ((h11.join h12).join (h13.join (h14.join h15)))).join (((h16.join h17).join (h18.join h19)).join ((h20.join h21).join (h22.join (h23.join h24)))))

end C20A
