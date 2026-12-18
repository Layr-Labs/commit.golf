import CommitGolfCandidate.C20B.Sub

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! The four sibling subtrees (starts chained from the height-one locator in `x27`) and
the two paired writers, 3088..3268. -/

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

theorem sub2_stage : Stage o td (fun s => Built td o i 3072 (l0 i) s ∧ KeyV i s) (fun s => Built td o i 3104 (l1 i) s ∧ KeyV i s) 3088 3093 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3088) (K := 64) (C := 1) (nn := 16) (D := 2) 2 chain2
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (p := 3090) (n := 0) (w := 3072) (j := T i 2) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt2 i; unfold T; omega) (by have := tgt2 i; unfold T; have := len; omega))

theorem sub3_stage : Stage o td (fun s => Built td o i 3104 (l1 i) s ∧ KeyV i s) (fun s => Built td o i 3200 (l2 i) s ∧ KeyV i s) 3093 3106 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3093) (K := 128) (C := 2) (nn := 8) (D := 4) 3 chain3
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3095) (n := 1) (w := 3104) (j := 2*T i 3) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3102) (w := 3168) (k := 64) (y := 3104) (jj := 2*T i 3) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3103) (n := 0) (w := 3168) (j := T i 3) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))))

theorem sub4_stage : Stage o td (fun s => Built td o i 3200 (l2 i) s ∧ KeyV i s) (fun s => Built td o i 3424 (l3 i) s ∧ KeyV i s) 3106 3135 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3106) (K := 256) (C := 4) (nn := 4) (D := 8) 4 chain4
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l2,l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3108) (n := 3) (w := 3200) (j := 4*T i 4) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3123) (w := 3328) (k := 128) (y := 3200) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3124) (n := 1) (w := 3328) (j := 2*T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3131) (w := 3392) (k := 64) (y := 3328) (jj := 2*T i 4) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3132) (n := 0) (w := 3392) (j := T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))))))

theorem sub5_stage : Stage o td (fun s => Built td o i 3424 (l3 i) s ∧ KeyV i s) (fun s => Built td o i 3904 (l4 i) s ∧ KeyV i s) 3135 3196 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3135) (K := 512) (C := 8) (nn := 2) (D := 16) 5 chain5
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l3,l2,l1,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3137) (n := 7) (w := 3424) (j := 8*T i 5) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3168) (w := 3680) (k := 256) (y := 3424) (jj := 8*T i 5) (cnt := 8)
    (by decide +kernel) n256 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3169) (n := 3) (w := 3680) (j := 4*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3184) (w := 3808) (k := 128) (y := 3680) (jj := 4*T i 5) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3185) (n := 1) (w := 3808) (j := 2*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3192) (w := 3872) (k := 64) (y := 3808) (jj := 2*T i 5) (cnt := 2)
    (by decide +kernel) n64 (by decide) (by simp))
  (level_stage o td i (p := 3193) (n := 0) (w := 3872) (j := T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))))))))

private theorem n832 : signExtend12 (BitVec.ofNat 12 3264) = BitVec.ofNat 64 (2^64-832) := by decide
private theorem n736 : signExtend12 (BitVec.ofNat 12 3360) = BitVec.ofNat 64 (2^64-736) := by decide

theorem pair23_stage : Stage o td (Built td o i 3904 (l4 i)) (Built td o i 3904 (l4 i)) 3196 3232
    [sibling td o i 2, sibling td o i 3] :=
  sub_pair o td i (p := 3196) (w := 3904) (k1 := 832) (k2 := 736) (y1 := 3072) (y2 := 3168)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n832 n736
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [l4,l3,l2,l1,T]) (by simp [l4,l3,l2,T])

theorem pair45_stage : Stage o td (Built td o i 3904 (l4 i)) (Built td o i 3904 (l4 i)) 3232 3268
    [sibling td o i 4, sibling td o i 5] :=
  sub_pair o td i (p := 3232) (w := 3904) (k1 := 512) (k2 := 32) (y1 := 3392) (y2 := 3872)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n512 n32
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [l4,l3,T]) (by simp [l4,T])

theorem lower_stage : Stage o td (fun s => Layer td o i 2048 32 s ∧ KeyV i s)
    (fun s => Chosen i s ∧ s.getReg .x11 = 64) 3088 3268
    [sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] :=
  Stage.mono (Stage.join (sub2_stage o td i) (Stage.join (sub3_stage o td i) (Stage.join (sub4_stage o td i)
    (Stage.join (sub5_stage o td i) (Stage.mono (Stage.join (pair23_stage o td i) (pair45_stage o td i))
      (fun s (h : Built td o i 3904 (l4 i) s ∧ KeyV i s) => h.1) (fun _ h => h))))))
    (fun s (h : Layer td o i 2048 32 s ∧ KeyV i s) => ⟨built_entry h.1,h.2⟩)
    (fun s (h : Built td o i 3904 (l4 i) s) => ⟨h.pick,h.ready.bytes⟩)

end
end C20B
