import CommitGolfCandidate.C20B.Scratch
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.FieldCutM

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048


/-- Rebuilt nodes at heights two to five are trimmed to 238 bits. -/
theorem local_top (o : Oracle) (td : TD) (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    (nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)).toNat < 2^(192+46) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have p2 : 4 ≤ 2^h := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) lo
  have p5 : 2^h ≤ 32 := by
    calc 2^h ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) hi
      _ = 32 := by norm_num
  have up : (LENGTH+i.val)/2^h < 8388608 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have dn : 524288 ≤ (LENGTH+i.val)/2^h := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc 524288 * 2^h ≤ 524288*32 := Nat.mul_le_mul_left _ p5
      _ ≤ LENGTH+i.val := by omega
  have xu : ((LENGTH+i.val)/2^h) ^^^ 1 < 8388608 := Nat.xor_lt_two_pow (n := 23) up (by decide)
  have xl : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
      have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  rw [rebuild_node o td _ xl (by omega)]
  unfold trimFor
  rw [if_pos (by omega)]
  simp only [projected, if_neg (by decide : (3:Nat) ≠ 0), if_neg (by decide : (3:Nat) ≠ 1),
    GradedTwoPermutation.Hybrid.pad238, BitVec.toNat_append]
  simp
  exact BitVec.isLt _

theorem Stage.mono {l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q P' Q' : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : Stage l₁ l₂ o td P Q p q l) (f : ∀ s, P' s → P s) (g : ∀ s, Q s → Q' s) :
    Stage l₁ l₂ o td P' Q' p q l := by
  intro s b fs pc pre stored stream room
  apply (h pc (f s pre) stored stream room).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,g t qt,fr,wt⟩

/-- The rebuilt height-1 sibling is trimmed to 240 bits. -/
theorem local_top1 (o : Oracle) (td : TD) (i : Index) :
    (nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1)).toNat < 2^(192+48) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have up : (LENGTH+i.val)/2^1 < 16777216 := by omega
  have dn : 8388608 ≤ (LENGTH+i.val)/2^1 := by omega
  have xu : ((LENGTH+i.val)/2^1) ^^^ 1 < 16777216 := Nat.xor_lt_two_pow (n := 24) up (by decide)
  have xl : 8388608 ≤ ((LENGTH+i.val)/2^1) ^^^ 1 := by
    have half : (((LENGTH+i.val)/2^1) ^^^ 1) / 2 = ((LENGTH+i.val)/2^1) / 2 := by
      have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^1) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  rw [rebuild_node o td _ (by omega) (by omega)]
  unfold trimFor
  rw [if_neg (by omega)]
  show (GradedParent.ShortTree.padLow _).toNat < _
  simp only [GradedParent.ShortTree.padLow, BitVec.toNat_append]
  simp
  exact BitVec.isLt _

/-- The level-one sibling, located in scratch, written by the 48-bit masked field writer. -/
theorem node_emitM (o : Oracle) (td : TD) (i : Index) :
    Stage 40 64 o td (fun s => (Located td o i 2048 32 1 s ∧
        s.getReg .x27 = bv (2048+32*localIndex i 1 32)) ∧ Consts s)
      (fun s => (Layer td o i 2048 32 s ∧
        s.getReg .x27 = bv (2048+32*localIndex i 1 32) ∧ s.getReg .x6 = 70368744177663) ∧ Consts s)
      3140 3159 [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨⟨⟨layer,y,src,al,lim,read⟩,key⟩,k⟩ := pre
  have w1 : sibling td o i 1 =
      (192+48, nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1)) := by
    unfold sibling; rw [if_neg (by decide)]; rfl
  rw [w1] at room ⊢
  have fit : s.getMem (bv (y+24)) &&& s.getReg .x14 = maskRemainder (s.getMem (bv (y+24))) 48 := by
    rw [k.2.1]
    exact mask48_fit (by decide) (by decide) al read rfl (local_top1 o td i)
  refine (emitM o pc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    layer.ready.bytes stream room src al (by unfold proofBase; omega) read fit).bind ?_
  rintro t ⟨pt,st,same,ts,keep⟩
  have code : covers 3158 [.SRLI .x6 .x14 2] = true := by decide +kernel
  have linear : linearOK t [.SRLI .x6 .x14 2] := by
    simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let v := seq t [.SRLI .x6 .x14 2]
  have shift : Stable t v :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have prev := st.trans shift
  have mask : v.getReg .x6 = 70368744177663 := by
    change t.getReg .x14 >>> (2 : Nat) = _
    rw [st.x14,k.2.1] <;> rfl
  apply (fixedStraight pt code linear).reaches.imp
  rintro _ ⟨pv,rfl⟩
  have sameMem : ∀ x : Word, x.toNat < proofBase → v.mem x = s.mem x := keep
  have c := ts.cursor
  exact ⟨pv,⟨⟨layer.move prev (by decide) (by decide) sameMem,same.trans key,mask⟩,
    k.move prev.rest⟩,⟨prev.rest,fun x _ u => sameMem x u⟩,
    ts.fast,ts.slow,ts.carry,c.fast,c.slow,c.used⟩

theorem height1 (o : Oracle) (td : TD) (i : Index) :
    Stage 40 64 o td (fun s => Chosen i s ∧ Consts s) (fun s => (Layer td o i 2048 32 s ∧
      s.getReg .x27 = bv (2048+32*localIndex i 1 32) ∧ s.getReg .x6 = 70368744177663) ∧ Consts s) 3002 3159 [sibling td o i 1] :=
  Stage.join (configure_stage o td i)
    (Stage.join (Stage.keep
      (Stage.join (build_stage o td i (p := 3009) (n := 31) (y := 2048) (d := 416) (e := 1) (z := 3136)
        (by decide) (by decide) (by decide) (by decide) (by decide) first_block (by decide) (by decide) (by decide))
      (locate_stageL o td i (p := 3136) (n := 32) (x := 2048) (h := 1) loc1c rfl
        (by decide +kernel) (by decide) (by decide) rfl (by decide) (by decide))))
    (node_emitM o td i))

end C20B
