import CommitGolfCandidate.C20B.Cached

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! Only heights three and four need rows above the fifteen first-layer nodes.
Heights two to four go straight to proof slots; height five uses the mirrored cache. -/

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

def l0 : List (Nat × Nat × Nat) :=
  [(1024+64*localIndex i 2 8,2*(((LENGTH+i.val)/2^2) ^^^ 1),2),
   (1024+128*localIndex i 3 4,2*(2*(((LENGTH+i.val)/2^3) ^^^ 1)),2*2),
   (1024+256*localIndex i 4 2,2*(4*(((LENGTH+i.val)/2^4) ^^^ 1)),2*4)]
def l3 : List (Nat × Nat × Nat) := (1536,2*T i 3,2) :: l0 i
def l4 : List (Nat × Nat × Nat) := (1728,2*T i 4,2) :: (1600,4*T i 4,4) :: l3 i

theorem sub3_stage : Stage 80 80 o td (fun s => Built 0 td o i 1536 (l0 i) s ∧ KeyV i s)
    (fun s => Built 0 td o i 1600 (l3 i) s ∧ KeyV i s) 3118 3127 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3118) (K := 128) (C := 2) (nn := 4) (D := 4) 3 chain3
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (p := 3120) (n := 1) (w := 1536) (j := 2*T i 3) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))

theorem sub4_stage : Stage 80 80 o td (fun s => Built 0 td o i 1600 (l3 i) s ∧ KeyV i s)
    (fun s => Lowered td o i 1792 (l4 i) s ∧ KeyV i s) 3127 3151 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3127) (K := 256) (C := 4) (nn := 2) (D := 8) 4 chain4
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3129) (n := 3) (w := 1600) (j := 4*T i 4) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3144) (w := 1728) (k := 128) (y := 1600) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stageN o td i (p := 3145) (n := 1) (w := 1728) (j := 2*T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))))

theorem root2_at : Stage 80 80 o td (fun s => Lowered td o i 1792 (l4 i) s ∧ KeyV i s)
    (PreRoot td o i 1792 (l4 i) (((LENGTH+i.val)/2^2) ^^^ 1)) 3151 3153 [] :=
  root2_stageN o td i (by decide +kernel) (by simp [l4,l3,l0]) (by decide)

theorem pair23_stage : StageX 8 80 128 o td (PreRoot td o i 1792 (l4 i) (((LENGTH+i.val)/2^2) ^^^ 1))
    (Lowered td o i 1792 (l4 i)) 3153 3184 [sibling td o i 2, sibling td o i 3] :=
  root_pair o td i (p := 3153) (d := 80) (c := 1536) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by have := tgt2 i; have := len; omega) (by have := tgt3 i; have := len; omega) (by simp [l4,l3,T])

theorem root4_at : Stage 128 128 o td (Lowered td o i 1792 (l4 i))
    (PreRoot td o i 1792 (l4 i) (((LENGTH+i.val)/2^4) ^^^ 1)) 3184 3185 [] :=
  set_stage o td i (c := 1728) (by decide +kernel) (by decide) (by decide) (by decide) (by simp [l4,T])

theorem sibling_wide (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (h : Nat) :
    8 ≤ 8*widths (· / 64) ((h::hs).map (sibling td o i)) := by
  have : 3 ≤ levelWidth h / 64 := by
    unfold levelWidth; split_ifs <;> omega
  simp only [List.map_cons,widths,List.sum_cons,sibling]
  omega

/-- The first cached hash lands 48 bytes past the height-five field: three later fields cover it. -/
theorem sibling_wide56 (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (a b c : Nat) :
    56 ≤ 8*widths (· / 64) ((a::b::c::hs).map (sibling td o i)) := by
  have w : ∀ h, 3 ≤ levelWidth h / 64 := by
    intro h; unfold levelWidth; split_ifs <;> omega
  have wa := w a
  have wb := w b
  have wc := w c
  simp only [List.map_cons,widths,List.sum_cons,sibling]
  omega

/-- The paired writers preserve both streams and all loop constants. -/
theorem lower_stage (hint : CachedPath td o i) :
    StageX 56 80 176 o td (fun s => (Holed td o i s ∧ KeyV i s) ∧ Consts s)
    (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s) 3118 3251
    [sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] :=
  StageX.mono (Stage.joinX (Stage.keep (sub3_stage o td i)) (Stage.joinX (Stage.keep (sub4_stage o td i))
    (Stage.joinX (Stage.keep (root2_at o td i)) (StageX.joinX (StageX.keep (pair23_stage o td i))
      (Stage.joinX (Stage.keep (root4_at o td i)) (cached_pair o td i hint (by have := tgt4 i; have := len; omega)))
      (sibling_wide td o i [5] 4)))))
    (fun s (h : (Holed td o i s ∧ KeyV i s) ∧ Consts s) =>
      ⟨⟨built_entry h.1.1,h.1.2⟩,h.2⟩) (fun _ h => h)

end
end C20B
