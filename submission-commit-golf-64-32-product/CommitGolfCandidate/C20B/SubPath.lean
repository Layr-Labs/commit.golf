import CommitGolfCandidate.C20B.Pack

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! The four sibling subtrees, 3091..3245: the subtrees at heights three to five are built
level by level into scratch (3072..3776) up to their roots' children, then the four roots are
compressed straight into their proof slots (`pack_stage`). -/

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

theorem sub3_stage : Stage 80 80 o td (fun s => Built td o i 3072 (l0 i) s ∧ KeyV i s)
    (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s) 3091 3100 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3091) (K := 128) (C := 2) (nn := 8) (D := 4) 3 chain3
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l0]) (by decide))
  (level_stage o td i (p := 3093) (n := 1) (w := 3072) (j := 2*T i 3) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt3 i; unfold T; omega) (by have := tgt3 i; unfold T; have := len; omega))

theorem sub4_stage : Stage 80 80 o td (fun s => Built td o i 3136 (l3 i) s ∧ KeyV i s)
    (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s) 3100 3125 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3100) (K := 256) (C := 4) (nn := 4) (D := 8) 4 chain4
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3102) (n := 3) (w := 3136) (j := 4*T i 4) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3117) (w := 3264) (k := 128) (y := 3136) (jj := 4*T i 4) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stage o td i (p := 3118) (n := 1) (w := 3264) (j := 2*T i 4) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt4 i; unfold T; omega) (by have := tgt4 i; unfold T; have := len; omega))))

theorem sub5_stage : Stage 80 80 o td (fun s => Built td o i 3328 (l4 i) s ∧ KeyV i s)
    (fun s => Lowered td o i 3776 (l5 i) s ∧ KeyV i s) 3125 3181 [] :=
  Stage.join (l := []) (chain_stage o td i (p := 3125) (K := 512) (C := 8) (nn := 2) (D := 16) 5 chain5
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) (by simp [l4,l3,l0]) (by decide))
  (Stage.join (l := []) (level_stage o td i (p := 3127) (n := 7) (w := 3328) (j := 8*T i 5) (by decide +kernel) (by unfold T; ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3158) (w := 3584) (k := 256) (y := 3328) (jj := 8*T i 5) (cnt := 8)
    (by decide +kernel) n256 (by decide) (by simp))
  (Stage.join (l := []) (level_stage o td i (p := 3159) (n := 3) (w := 3584) (j := 4*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))
  (Stage.join (l := []) (cont_stage o td i (p := 3174) (w := 3712) (k := 128) (y := 3584) (jj := 4*T i 5) (cnt := 4)
    (by decide +kernel) n128 (by decide) (by simp))
  (level_stageN o td i (p := 3175) (n := 1) (w := 3712) (j := 2*T i 5) (by decide +kernel) (by ring) (by decide)
    (by decide) (by have := tgt5 i; unfold T; omega) (by have := tgt5 i; unfold T; have := len; omega))))))

theorem root2_at : Stage 80 80 o td (fun s => Lowered td o i 3776 (l5 i) s ∧ KeyV i s)
    (PreRoot td o i 3776 (l5 i) (((LENGTH+i.val)/2^2) ^^^ 1)) 3181 3183 [] :=
  root2_stageN o td i (by decide +kernel) (by simp [l5,l4,l3,l0]) (by decide)

theorem pack_stage : StageX 8 80 176 o td (PreRoot td o i 3776 (l5 i) (T i 2))
    (Lowered td o i 3776 (l5 i)) 3183 3246
    [sibling td o i 2,sibling td o i 3,sibling td o i 4,sibling td o i 5] := by
  intro s b fs pc pre _ stream room extra
  have e (x y z u : Nat × Digest) : fs ++ [x,y,z,u] = fs ++ [x] ++ [y] ++ [z] ++ [u] := by simp
  rw [e] at room extra ⊢
  have a2 := root_end o td i fs (h := 2) (by decide) (by decide)
  have a3 := root_end o td i (fs++[sibling td o i 2]) (h := 3) (by decide) (by decide)
  have a4 := root_end o td i (fs++[sibling td o i 2]++[sibling td o i 3]) (h := 4) (by decide) (by decide)
  have a5 := root_end o td i (fs++[sibling td o i 2]++[sibling td o i 3]++[sibling td o i 4]) (h := 5) (by decide) (by decide)
  have base := room.left.left.left.left
  have pend : Pending 80 s b fs fs := ⟨stream.fast,stream.slow,stream.carry,stream.cursor⟩
  have r1 : Collector .x1 := Or.inl rfl
  have r2 : Collector .x2 := Or.inr (Or.inl rfl)
  have r6 : Collector .x6 := Or.inr (Or.inr (Or.inl rfl))
  have r27 : Collector .x27 := Or.inr (Or.inr (Or.inr rfl))
  refine (collect_root o td i (p := 3183) (lag := 80) (h := 2) r1 (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide) (by decide) (by decide) (by have := tgt2 i; have := len;omega)
    pc pre pend room.left.left.left.left base (by omega)).bind ?_
  rintro s2 ⟨p2,l2,f2,h2,b2,_⟩
  refine (select_root o td i (p := 3189) (j := T i 3) (c := 1024) (by decide +kernel) (by decide)
    (by decide) (by decide) (by simp [l5,l4,l3,T]) p2 l2 h2).bind ?_
  rintro u3 ⟨q3,x3,g3,y3,d3⟩
  refine (collect_root o td i (p := 3190) (lag := 104) (h := 3) r2 (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide) (by decide) (by decide) (by have := tgt3 i; have := len;omega)
    q3 x3 y3 room.left.left.left base (by omega)).bind ?_
  rintro s3 ⟨p3,l3,f3,h3,b3,k3⟩
  refine (select_root o td i (p := 3196) (j := T i 4) (c := 1216) (by decide +kernel) (by decide)
    (by decide) (by decide) (by simp [l5,l4,T]) p3 l3 h3).bind ?_
  rintro u4 ⟨q4,x4,g4,y4,d4⟩
  refine (collect_root o td i (p := 3197) (lag := 128) (h := 4) r6 (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide) (by decide) (by decide) (by have := tgt4 i; have := len;omega)
    q4 x4 y4 room.left.left base (by omega)).bind ?_
  rintro s4 ⟨p4,l4,f4,h4,b4,k4⟩
  refine (select_root o td i (p := 3203) (j := T i 5) (c := 1664) (by decide +kernel) (by decide)
    (by decide) (by decide) (by simp [l5,T]) p4 l4 h4).bind ?_
  rintro u5 ⟨q5,x5,g5,y5,d5⟩
  refine (collect_root o td i (p := 3204) (lag := 152) (h := 5) r27 (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide) (by decide) (by decide) (by have := tgt5 i; have := len;omega)
    q5 x5 y5 room.left base (by omega)).bind ?_
  rintro s5 ⟨p5,l5,f5,h5,b5,k5⟩
  have a := assembled_bits (s := s5) (xs := restPart (sibling td o i 2).1 (sibling td o i 2).2)
    (ys := restPart (sibling td o i 3).1 (sibling td o i 3).2)
    (zs := restPart (sibling td o i 4).1 (sibling td o i 4).2)
    (by rw [k5 _ r1 (by decide),d5 _ r1,k4 _ r1 (by decide),d4 _ r1,k3 _ r1 (by decide),d3 _ r1];exact b2)
    (by rw [k5 _ r2 (by decide),d5 _ r2,k4 _ r2 (by decide),d4 _ r2];exact b3)
    (by rw [k5 _ r6 (by decide),d5 _ r6];exact b4) b5
    (root_size o td i (by decide) (by decide)) (root_size o td i (by decide) (by decide))
    (root_size o td i (by decide) (by decide)) (root_size o td i (by decide) (by decide))
  apply (finish_pack o p5 h5 l5.low.bytes room base (by
    dsimp only at a ⊢
    simp only [slowBits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.append_assoc]
    rw [List.append_assoc _ (wholeBits _) (wholeBits _),List.append_assoc _ (wholeBits _) (_ ++ _),
      ← List.append_assoc (wholeBits _) (wholeBits _) (wholeBits _),← a]
    simp only [List.append_assoc])).imp
  rintro v ⟨pv,k,mem,sv⟩
  have frame := f2.trans (g3.trans (f3.trans (g4.trans (f4.trans (g5.trans f5)))))
  exact ⟨pv,l5.move k mem,frame.trans ⟨k.save.rest,fun z _ hz => mem z hz⟩,sv⟩

theorem sibling_wide (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (h : Nat) :
    8 ≤ 8*widths (· / 64) ((h::hs).map (sibling td o i)) := by
  have : 3 ≤ levelWidth h / 64 := by
    unfold levelWidth; split_ifs <;> omega
  simp only [List.map_cons,widths,List.sum_cons,sibling]
  omega

/-- The four siblings. The fourth root overhangs its field by eight bytes, which
the first retained field covers (`StageX`). -/
theorem lower_stage : StageX 8 80 176 o td (fun s => Layer td o i 2048 32 s ∧ KeyV i s)
    (fun s => Chosen i s ∧ s.getReg .x11 = 64) 3091 3246
    [sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] :=
  StageX.mono (Stage.joinX (sub3_stage o td i) (Stage.joinX (sub4_stage o td i)
    (Stage.joinX (sub5_stage o td i) (Stage.joinX (root2_at o td i)
      (pack_stage o td i)))))
    (fun s (h : Layer td o i 2048 32 s ∧ KeyV i s) => ⟨built_entry h.1,h.2⟩)
    (fun s (h : Lowered td o i 3776 (l5 i) s) => ⟨h.pick,h.low.bytes⟩)

end
end C20B
