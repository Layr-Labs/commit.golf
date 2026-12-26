import CommitGolfCandidate.C20A.UpperStep
import CommitGolfCandidate.C20A.HighCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048
attribute [local irreducible] rd put

def reps (j : Fin 8) :=
  match j.val with | 0 => 3 | 1 => 3 | 2 => 6 | 3 => 6 | 4 => 12 | _ => 17
def width (j : Fin 8) :=
  match j.val with | 0 => 235 | 1 => 235 | 2 => 233 | 3 => 233 | 4 => 231 | _ => 230
def rowCount (j : Fin 8) := 2^(15-j.val)

theorem rowBounds (j : Fin 8) : 256 ≤ rowCount j ∧ 2 * rowCount j ≤ 65536 := by
  fin_cases j <;> decide

structure Upper (b : Ctx) (tree : Tree) : Prop where
  soft : ∀ n, 0 < n → n < 262144 → (n < 256 ∨ 65536 ≤ n) →
    tree n = keepLow 238 (pairHash b tree n)
  hard : ∀ j : Fin 8, ∀ n, rowCount j ≤ n → n < 2*rowCount j →
    tree n = hardValue b tree (9+j.val) (reps j) (width j) n

private def zeroFT (f : F) : F := ⟨f.b, 0, f.y⟩

private theorem zeroFT_val (t i : Nat) (f : F) : (zeroFT f).val t i = f.val 0 i := by
  simp only [zeroFT, F.val, F.raw, Nat.zero_mul, Nat.mul_zero]

private def zeroActT : Act → Act
  | .hash a d => .hash (zeroFT a) (zeroFT d)
  | .perm a d => .perm (zeroFT a) (zeroFT d)
  | .coin a => .coin (zeroFT a)
  | .sh a d => .sh (zeroFT a) (zeroFT d)
  | .ld29 a => .ld29 (zeroFT a)
  | .ld30 a => .ld30 (zeroFT a)
  | .ld7 a => .ld7 (zeroFT a)
  | .lh7 a => .lh7 (zeroFT a)
  | .sd29 a => .sd29 (zeroFT a)
  | .sd30 a => .sd30 (zeroFT a)
  | .sd7 a => .sd7 (zeroFT a)
  | .sw7 a => .sw7 (zeroFT a)
  | .xor => .xor
  | .mask f => .mask (zeroFT f)
  | .set29 f => .set29 (zeroFT f)

private theorem tick_zeroActT (b : Ctx) (t i : Nat) (d : Data) (a : Act) :
    tick b t i d (zeroActT a) = tick b 0 i d a := by
  cases a <;> dsimp only [zeroActT, tick] <;> repeat rw [zeroFT_val]

private theorem play_zeroActT (b : Ctx) (t i : Nat) (d : Data) (ops : List Act) :
    play b t i d (ops.map zeroActT) = play b 0 i d ops := by
  unfold play
  rw [List.foldl_map, show (fun acc x => tick b t i acc (zeroActT x)) = tick b 0 i from
    funext fun acc => funext fun x => tick_zeroActT b t i acc x]

private theorem maps_zeroActT {b : Ctx} {t i : Nat} {ops : List Act} {P Q : Inv}
    (eq : ops.map zeroActT = ops) (h : Maps b 0 i ops P Q) : Maps b t i ops P Q := by
  intro d hd
  rw [← eq, play_zeroActT]
  exact h d hd

private theorem soft7Ops_zero : soft7Ops.map zeroActT = soft7Ops := rfl

private theorem softOps_zero (n : Nat) : (softOps n).map zeroActT = softOps n := rfl

private theorem hardOps_zero (n h k w : Nat) : (hardOps n h k w).map zeroActT = hardOps n h k w := by
  simp only [hardOps, cutOps, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
  rfl

variable {b : Ctx} {tree : Tree} {a z e : Site} {u u_c m m_in tot c : Nat}

theorem bandEnd {msg : MessageAt} {P : Inv} {n h : Nat}
    (v : Way b 0 a z c P (Layer b msg tree n h n)) :
    Way b 0 a z c P (Band b msg tree n) :=
  fun s hs q pre c' tail => v s hs q pre c' (fun m j hm post => tail m j hm post.close)

theorem softBand (law : Upper b tree) (msg : MessageAt) (u m tot : Nat)
    (hm : u * (m + 1) = tot) (hn : tot ≤ 65536) (ok : 2*tot ≤ 256 ∨ 65536 ≤ tot)
    (enter' : Connects 0 a e u_c []) (loop : Repeats 0 m e z c (batchOps u (softOps tot) u)) :
    Way b 0 a z (u_c+(m+1)*c) (Band b msg tree (2*tot)) (Band b msg tree tot) := by
  apply bandEnd (h:=0)
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree tot)).join
  have eq : Layer b msg tree tot 0 tot = Layer b msg tree tot 0 (u * (m + 1)) := by rw [hm]
  rw [eq]
  apply loop b 0 le_rfl (fun i => Layer b msg tree tot 0 (u * i))
  intro i hi
  rw [Nat.mul_succ]
  refine batchMap (P := Layer b msg tree tot 0) u (fun k hk => ?_)
  have hle : u * i ≤ u * m := Nat.mul_le_mul_left u hi
  have hlt : u * i + k < tot := by rw [← hm, Nat.mul_succ]; omega
  exact softMap b msg tree (by omega) hlt (by omega) (by omega) (law.soft _ (by omega) (by omega) (by omega))

theorem softBandJ (law : Upper b tree) (msg : MessageAt) (m m_in u_t tot : Nat)
    (hut : m_in + 1 = u_t)
    (hm : (m + 1) * u_t = tot) (hn : tot ≤ 65536) (ok : 2*tot ≤ 256 ∨ 65536 ≤ tot)
    (enter' : Connects 0 a e u_c [])
    (loop : OuterRepeats m m_in e z c ((softOps tot).map (subActT u_t))) :
    Way b 0 a z (u_c+((m+1)*(u_t*c)+2*m+1)) (Band b msg tree (2*tot)) (Band b msg tree tot) := by
  subst hut
  apply bandEnd (h:=0)
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree tot)).join
  have eq : Layer b msg tree tot 0 tot = Layer b msg tree tot 0 ((m + 1) * (m_in + 1)) := by rw [hm]
  rw [eq]
  apply loop b (fun idx => Layer b msg tree tot 0 idx)
  intro t ht i hi
  apply map_subActT
  have hlt : (m_in + 1) * t + i < tot := by
    have ut := Nat.mul_le_mul_left (m_in + 1) ht
    have hm' : (m + 1) * (m_in + 1) = (m_in + 1) * m + (m_in + 1) := by
      rw [Nat.mul_comm (m + 1) (m_in + 1), Nat.mul_add, Nat.mul_one]
    omega
  exact maps_zeroActT (softOps_zero tot)
    (softMap b msg tree (by omega) hlt (by omega) (by omega) (law.soft _ (by omega) (by omega) (by omega)))

/-- Height 7: the children are the height-6 roots stored in the block holes. -/
theorem softBandJ7 (law : Upper b tree) (msg : MessageAt) (m m_in u_t : Nat)
    (hut : m_in + 1 = u_t) (hm : (m + 1) * u_t = 131072)
    (enter' : Connects 0 a e u_c [])
    (loop : OuterRepeats m m_in e z c (soft7Ops.map (subActT u_t))) :
    Way b 0 a z (u_c+((m+1)*(u_t*c)+2*m+1)) (Band b msg tree 262144) (Band b msg tree 131072) := by
  subst hut
  apply bandEnd (h:=0)
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree 131072)).join
  have eq : Layer b msg tree 131072 0 131072 =
      Layer b msg tree 131072 0 ((m + 1) * (m_in + 1)) := by rw [hm]
  rw [eq]
  apply loop b (fun idx => Layer b msg tree 131072 0 idx)
  intro t ht i hi
  apply map_subActT
  have hlt : (m_in + 1) * t + i < 131072 := by
    have ut := Nat.mul_le_mul_left (m_in + 1) ht
    have hm' : (m + 1) * (m_in + 1) = (m_in + 1) * m + (m_in + 1) := by
      rw [Nat.mul_comm (m + 1) (m_in + 1), Nat.mul_add, Nat.mul_one]
    omega
  exact maps_zeroActT soft7Ops_zero
    (softMap7 b msg tree hlt (law.soft _ (by omega) (by omega) (by omega)))

theorem hardBandJ (law : Upper b tree) (msg : MessageAt) (j : Fin 8)
    (u h rep w m m_in u_t tot : Nat)
    (hj : 9 + j.val = h) (hr : reps j = rep) (hw : width j = w) (hut : m_in + 1 = u_t)
    (hm : u * ((m + 1) * u_t) = tot) (hn : tot ≤ 131072) (size : rowCount j = tot)
    (enter' : Connects 0 a e u_c (headerOps h))
    (loop : OuterRepeats m m_in e z c
      ((batchOps u (hardOps tot h rep w) u).map (subActT u_t))) :
    Way b 0 a z (u_c+((m+1)*(u_t*c)+2*m+1)) (Band b msg tree (2*tot)) (Band b msg tree tot) := by
  subst hj; subst hr; subst hw; subst hut
  apply bandEnd (h:=9+j.val)
  apply (enter' b 0 le_rfl _ _ (hardStart b msg tree tot _ (by omega))).join
  have eq : Layer b msg tree tot (9+j.val) tot = Layer b msg tree tot (9+j.val) (u * ((m + 1) * (m_in + 1))) := by rw [hm]
  rw [eq]
  apply loop b (fun idx => Layer b msg tree tot (9+j.val) (u * idx))
  intro t ht i hi
  rw [show u * ((m_in + 1) * t + i + 1) = u * ((m_in + 1) * t + i) + u by rw [Nat.mul_add, Nat.mul_one]]
  apply map_subActT
  refine batchMap (u := u) (ops := hardOps tot (9+j.val) (reps j) (width j))
    (P := Layer b msg tree tot (9+j.val)) u (fun k hk => ?_)
  have hidx : (m_in + 1) * t + i < (m + 1) * (m_in + 1) := by
    have ut := Nat.mul_le_mul_left (m_in + 1) ht
    have hm' : (m + 1) * (m_in + 1) = (m_in + 1) * m + (m_in + 1) := by
      rw [Nat.mul_comm (m + 1) (m_in + 1), Nat.mul_add, Nat.mul_one]
    omega
  have hlt : u * ((m_in + 1) * t + i) + k < tot := by
    have uu := Nat.mul_le_mul_left u (Nat.succ_le_of_lt hidx)
    rw [Nat.mul_succ] at uu
    rw [← hm]; omega
  exact maps_zeroActT (hardOps_zero tot (9+j.val) (reps j) (width j))
    (hardMap b msg tree hn hlt (by omega) (by omega)
      (by unfold reps; fin_cases j <;> simp) (by unfold width; fin_cases j <;> simp)
      (by unfold width; fin_cases j <;> simp)
      (by have r := rowBounds j; rw [size] at r; omega) (law.hard j _ (by omega) (by omega)))

private theorem way_cast {t c' : Nat} {P Q : Inv}
    (h : Way b t a z c P Q) (hc : c = c') : Way b t a z c' P Q :=
  hc ▸ h

set_option maxHeartbeats 5000000 in
theorem highBands (law : Upper b tree) (msg : MessageAt) :
    Way b 0 header7 exitBlock 5293528 (Band b msg tree 262144) (Band b msg tree 1) := by
  have h7 := softBandJ7 law msg 127 1023 1024 rfl rfl check_entry7 check_loop7
  have h8 := softBandJ law msg 63 1023 1024 65536 rfl rfl (by decide) (by decide) check_entry8 check_loop8
  have h9 := hardBandJ law msg 0 128 9 3 235 31 7 8 32768 rfl rfl rfl rfl rfl (by decide) rfl check_entry9 check_loop9
  have h10 := hardBandJ law msg 1 128 10 3 235 31 3 4 16384 rfl rfl rfl rfl rfl (by decide) rfl check_entry10 check_loop10
  have h11 := hardBandJ law msg 2 128 11 6 233 15 3 4 8192 rfl rfl rfl rfl rfl (by decide) rfl check_entry11 check_loop11
  have h12 := hardBandJ law msg 3 128 12 6 233 15 1 2 4096 rfl rfl rfl rfl rfl (by decide) rfl check_entry12 check_loop12
  have h13 := hardBandJ law msg 4 128 13 12 231 15 0 1 2048 rfl rfl rfl rfl rfl (by decide) rfl check_entry13 check_loop13
  have h14 := hardBandJ law msg 5 128 14 17 230 7 0 1 1024 rfl rfl rfl rfl rfl (by decide) rfl check_entry14 check_loop14
  have h15 := hardBandJ law msg 6 128 15 17 230 3 0 1 512 rfl rfl rfl rfl rfl (by decide) rfl check_entry15 check_loop15
  have h16 := hardBandJ law msg 7 128 16 17 230 1 0 1 256 rfl rfl rfl rfl rfl (by decide) rfl check_entry16 check_loop16
  have h17 := softBand law msg 128 0 128 rfl (by decide) (by decide) check_entry17 check_loop17
  have h18 := softBand law msg 64 0 64 rfl (by decide) (by decide) check_entry18 check_loop18
  have h19 := softBand law msg 32 0 32 rfl (by decide) (by decide) check_entry19 check_loop19
  have h20 := softBand law msg 16 0 16 rfl (by decide) (by decide) check_entry20 check_loop20
  have h21 := softBand law msg 8 0 8 rfl (by decide) (by decide) check_entry21 check_loop21
  have h22 := softBand law msg 4 0 4 rfl (by decide) (by decide) check_entry22 check_loop22
  have h23 := softBand law msg 2 0 2 rfl (by decide) (by decide) check_entry23 check_loop23
  have h24 := softBand law msg 1 0 1 rfl (by decide) (by decide) check_entry24 check_loop24
  exact way_cast ((((h7.join h8).join (h9.join h10)).join ((h11.join h12).join (h13.join (h14.join h15)))).join (((h16.join h17).join (h18.join h19)).join ((h20.join h21).join (h22.join (h23.join h24))))) rfl

end C20A
