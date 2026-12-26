import CommitGolfCandidate.C20B.Root

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! The four sibling subtrees, 3043..3240: the subtrees at heights three to five are built
level by level into scratch (3072..3776) up to their roots' children, then the four roots are
compressed straight into their proof slots (`root_pair`). -/

private theorem len : LENGTH = 16777216 := rfl
theorem tgt2 (i : Index) : 4194304 ≤ ((LENGTH+i.val)/2^2) ^^^ 1 ∧ ((LENGTH+i.val)/2^2) ^^^ 1 < 8388608 :=
  target_range i (h := 2) (by decide) (by decide)
theorem tgt3 (i : Index) : 2097152 ≤ ((LENGTH+i.val)/2^3) ^^^ 1 ∧ ((LENGTH+i.val)/2^3) ^^^ 1 < 4194304 :=
  target_range i (h := 3) (by decide) (by decide)
theorem tgt4 (i : Index) : 1048576 ≤ ((LENGTH+i.val)/2^4) ^^^ 1 ∧ ((LENGTH+i.val)/2^4) ^^^ 1 < 2097152 :=
  target_range i (h := 4) (by decide) (by decide)
theorem tgt5 (i : Index) : 524288 ≤ ((LENGTH+i.val)/2^5) ^^^ 1 ∧ ((LENGTH+i.val)/2^5) ^^^ 1 < 1048576 :=
  target_range i (h := 5) (by decide) (by decide)

private theorem n64 : signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (2^64-64) := by decide
private theorem n128 : signExtend12 (BitVec.ofNat 12 3968) = BitVec.ofNat 64 (2^64-128) := by decide
private theorem n256 : signExtend12 (BitVec.ofNat 12 3840) = BitVec.ofNat 64 (2^64-256) := by decide
private theorem n512 : signExtend12 (BitVec.ofNat 12 3584) = BitVec.ofNat 64 (2^64-512) := by decide
private theorem n32 : signExtend12 (BitVec.ofNat 12 4064) = BitVec.ofNat 64 (2^64-32) := by decide

section
variable (o : Oracle) (td : TD) (i : Index)

def T (h : Nat) := ((LENGTH+i.val)/2^h) ^^^ 1

def l0 : List (Nat × Nat × Nat) := [(2048,groupBase i 32,32)]
def l3 : List (Nat × Nat × Nat) := (3072,2*T i 3,2) :: l0 i
def l4 : List (Nat × Nat × Nat) := (3264,2*T i 4,2) :: (3136,4*T i 4,4) :: l3 i
def l5 : List (Nat × Nat × Nat) := (3712,2*T i 5,2) :: (3584,4*T i 5,4) :: (3328,8*T i 5,8) :: l4 i

theorem sub3_stage : Stage 72 72 o td (fun s => Built td o i 3072 (l0 i) s ∧ KeyV i s)
    (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s) 3043 3052 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3043) (K := 128) (C := 2) (nn := 8) (D := 4) 3 chain3
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (e := 1) (p := 3045) (n := 1) (w := 3072) (j := 2*T i 3) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega) (by have := tgt3 i; unfold T; omega))

theorem sub4_stage : Stage 72 72 o td (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s)
    (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s) 3052 3085 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3052) (K := 256) (C := 4) (nn := 4) (D := 8) 4 chain4
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (e := 1) (p := 3054) (n := 3) (w := 3136) (j := 4*T i 4) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega) (by have := tgt4 i; unfold T; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3069) (w := 3264) (k := 128) (y := 3136) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stage o td i (e := 5) (p := 3070) (n := 1) (w := 3264) (j := 2*T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega) (by have := tgt4 i; unfold T; omega))))

theorem sub5_stage : Stage 72 72 o td (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s)
    (fun s => Lowered td o i 3776 (l5 i) s ∧ KeyV i s) 3085 3165 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3085) (K := 512) (C := 8) (nn := 2) (D := 16) 5 chain5
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l4,l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (e := 1) (p := 3087) (n := 7) (w := 3328) (j := 8*T i 5) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega) (by have := tgt5 i; unfold T; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3118) (w := 3584) (k := 256) (y := 3328) (jj := 8*T i 5) (cnt := 8)
    (by decide +kernel) n256 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (e := 5) (p := 3119) (n := 3) (w := 3584) (j := 4*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega) (by have := tgt5 i; unfold T; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3150) (w := 3712) (k := 128) (y := 3584) (jj := 4*T i 5) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stageN o td i (p := 3151) (n := 1) (w := 3712) (j := 2*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))))))

theorem root2_at : Stage 72 72 o td (fun s => Lowered td o i 3776 (l5 i) s ∧ KeyV i s)
    (PreRoot td o i 3776 (l5 i) (((LENGTH+i.val)/2^2) ^^^ 1)) 3165 3167 [] :=
  root2_stageN o td i (by decide +kernel) (by simp [l5,l4,l3,l0]) (by decide)

theorem pair23_stage : StageX 8 72 120 o td (PreRoot td o i 3776 (l5 i) (((LENGTH+i.val)/2^2) ^^^ 1))
    (Lowered td o i 3776 (l5 i)) 3167 3206 [sibling td o i 2, sibling td o i 3] :=
  root_pair o td i (p := 3167) (d := 72) (c := 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by have := tgt2 i; have := len; omega) (by have := tgt3 i; have := len; omega) (by simp [l5,l4,l3,T])

theorem root4_at : Stage 120 120 o td (Lowered td o i 3776 (l5 i))
    (PreRoot td o i 3776 (l5 i) (((LENGTH+i.val)/2^4) ^^^ 1)) 3206 3207 [] :=
  set_stage o td i (c := 1216) (by decide +kernel) (by decide) (by decide) (by decide) (by simp [l5,l4,T])

theorem pair45_stage : StageX 8 120 168 o td (PreRoot td o i 3776 (l5 i) (((LENGTH+i.val)/2^4) ^^^ 1))
    (Lowered td o i 3776 (l5 i)) 3207 3246 [sibling td o i 4, sibling td o i 5] :=
  root_pair o td i (p := 3207) (d := 120) (c := 1664) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by have := tgt4 i; have := len; omega) (by have := tgt5 i; have := len; omega) (by simp [l5,T])

theorem sibling_wide (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (h : Nat) :
    8 ≤ 8*widths (· / 64) ((h::hs).map (sibling td o i)) := by
  have : 3 ≤ levelWidth h / 64 := by
    unfold levelWidth; split_ifs <;> omega
  simp only [List.map_cons,widths,List.sum_cons,sibling]
  omega

/-- The four siblings. Root B of the second pair overhangs its field by eight bytes, which
the first retained field covers (`StageX`). -/
theorem lower_stage : StageX 8 72 168 o td (fun s => Layer td o i 2048 32 s ∧ KeyV i s)
    (fun s => Chosen i s ∧ s.getReg .x11 = 64) 3043 3246
    [sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] :=
  StageX.mono (Stage.joinX (sub3_stage o td i) (Stage.joinX (sub4_stage o td i)
    (Stage.joinX (sub5_stage o td i) (Stage.joinX (root2_at o td i)
      (StageX.joinX (pair23_stage o td i) (Stage.joinX (root4_at o td i) (pair45_stage o td i))
        (sibling_wide td o i [5] 4))))))
    (fun s (h : Layer td o i 2048 32 s ∧ KeyV i s) => ⟨built_entry h.1,h.2⟩)
    (fun s (h : Lowered td o i 3776 (l5 i) s) => ⟨h.pick,h.low.bytes⟩)

end
end C20B
