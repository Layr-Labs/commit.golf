import CommitGolfCandidate.C20B.Sub

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! The four sibling subtrees and the two paired writers, 3080..3268. -/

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
def l1 : List (Nat × Nat × Nat) := (3072,T i 2,1) :: l0 i
def l2 : List (Nat × Nat × Nat) := (3168,T i 3,1) :: (3104,2*T i 3,2) :: l1 i
def l3 : List (Nat × Nat × Nat) := (3392,T i 4,1) :: (3328,2*T i 4,2) :: (3200,4*T i 4,4) :: l2 i
def l4 : List (Nat × Nat × Nat) := (3872,T i 5,1) :: (3808,2*T i 5,2) :: (3680,4*T i 5,4) ::
  (3424,8*T i 5,8) :: l3 i

theorem sub2_stage : Stage o td (Built td o i 3072 (l0 i)) (Built td o i 3104 (l1 i)) 3080 3087 [] :=
  Stage.join (l := []) (start_stage o td i (p := 3080) (K := 64) (C := 1) (nn := 16) (m := 15) 2 start2
    (by decide) rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (p := 3084) (n := 0) (w := 3072) (j := T i 2) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt2 i; unfold T; omega) (by have := tgt2 i; unfold T; have := len; omega))

theorem sub3_stage : Stage o td (Built td o i 3104 (l1 i)) (Built td o i 3200 (l2 i)) 3087 3102 [] :=
  Stage.join (l := []) (start_stage o td i (p := 3087) (K := 128) (C := 2) (nn := 8) (m := 7) 3 start3
    (by decide) rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3091) (n := 1) (w := 3104) (j := 2*T i 3) (by decide +kernel)
    (by unfold T; ring) (by decide) (by decide) (by have := tgt3 i; unfold T; omega)
    (by have := tgt3 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3098) (w := 3168) (k := 64) (y := 3104) (jj := 2*T i 3) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3099) (n := 0) (w := 3168) (j := T i 3) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))))

theorem pair23_stage : Stage o td (Built td o i 3200 (l2 i)) (Built td o i 3200 (l2 i)) 3102 3138
    [sibling td o i 2, sibling td o i 3] :=
  sub_pair o td i (p := 3102) (w := 3200) (k1 := 128) (k2 := 32) (y1 := 3072) (y2 := 3168)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n128 n32
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [l2,l1,T]) (by simp [l2,T])

theorem sub4_stage : Stage o td (Built td o i 3200 (l2 i)) (Built td o i 3424 (l3 i)) 3138 3169 [] :=
  Stage.join (l := []) (start_stage o td i (p := 3138) (K := 256) (C := 4) (nn := 4) (m := 3) 4 start4
    (by decide) rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [l2,l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3142) (n := 3) (w := 3200) (j := 4*T i 4) (by decide +kernel)
    (by unfold T; ring) (by decide) (by decide) (by have := tgt4 i; unfold T; omega)
    (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3157) (w := 3328) (k := 128) (y := 3200) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3158) (n := 1) (w := 3328) (j := 2*T i 4) (by decide +kernel)
    (by ring) (by decide) (by decide) (by have := tgt4 i; unfold T; omega)
    (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3165) (w := 3392) (k := 64) (y := 3328) (jj := 2*T i 4) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3166) (n := 0) (w := 3392) (j := T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))))))

theorem sub5_stage : Stage o td (Built td o i 3424 (l3 i)) (Built td o i 3904 (l4 i)) 3169 3232 [] :=
  Stage.join (l := []) (start_stage o td i (p := 3169) (K := 512) (C := 8) (nn := 2) (m := 1) 5 start5
    (by decide) rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [l3,l2,l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3173) (n := 7) (w := 3424) (j := 8*T i 5) (by decide +kernel)
    (by unfold T; ring) (by decide) (by decide) (by have := tgt5 i; unfold T; omega)
    (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3204) (w := 3680) (k := 256) (y := 3424) (jj := 8*T i 5) (cnt := 8)
    (by decide +kernel) n256 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3205) (n := 3) (w := 3680) (j := 4*T i 5) (by decide +kernel)
    (by ring) (by decide) (by decide) (by have := tgt5 i; unfold T; omega)
    (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3220) (w := 3808) (k := 128) (y := 3680) (jj := 4*T i 5) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3221) (n := 1) (w := 3808) (j := 2*T i 5) (by decide +kernel)
    (by ring) (by decide) (by decide) (by have := tgt5 i; unfold T; omega)
    (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3228) (w := 3872) (k := 64) (y := 3808) (jj := 2*T i 5) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3229) (n := 0) (w := 3872) (j := T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))))))))

theorem pair45_stage : Stage o td (Built td o i 3904 (l4 i)) (Built td o i 3904 (l4 i)) 3232 3268
    [sibling td o i 4, sibling td o i 5] :=
  sub_pair o td i (p := 3232) (w := 3904) (k1 := 512) (k2 := 32) (y1 := 3392) (y2 := 3872)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n512 n32
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [l4,l3,T]) (by simp [l4,T])

theorem lower_stage : Stage o td (Layer td o i 2048 32) (fun s => Chosen i s ∧ s.getReg .x11 = 64) 3080 3268
    [sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] :=
  Stage.mono (Stage.join (sub2_stage o td i) (Stage.join (sub3_stage o td i) (Stage.join (pair23_stage o td i)
    (Stage.join (sub4_stage o td i) (Stage.join (sub5_stage o td i) (pair45_stage o td i))))))
    (fun _ h => built_entry h) (fun _ h => ⟨h.pick,h.ready.bytes⟩)

end
end C20B
