import CommitGolfCandidate.C20B.BuildRows

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem xor_low (a b : Nat) (even : a%2=0) : (a+b) ^^^ 1 = a+(b ^^^ 1) := by
  by_cases h : b%2=0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr (by omega : (a+b)%2 = 0)),
      Nat.xor_one_of_even (Nat.even_iff.mpr h)];omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : (a+b)%2 = 1)),
      Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : b%2=1))];omega

def localIndex (i : Index) (h n : Nat) := (i.val/2^h % n) ^^^ 1

theorem local_address (i : Index) {h n : Nat} (lo : 1 ≤ h) (hi : h ≤ 4)
    (width : n = 2^(5-h)) :
    localIndex i h n < n ∧
      groupBase i n + localIndex i h n = ((LENGTH+i.val)/2^h) ^^^ 1 := by
  constructor
  · apply width.symm ▸ Nat.xor_lt_two_pow (n := 5-h) (Nat.mod_lt _ (by positivity))
    rw [width];interval_cases h <;> decide
  have e : (LENGTH+i.val)/2^h = groupBase i n + (i.val/2^h % n) := by
    have len : LENGTH=16777216 := rfl
    unfold groupBase
    subst n
    interval_cases h <;> omega
  have even : groupBase i n % 2=0 := by
    unfold groupBase;subst n;interval_cases h <;> omega
  rw [e,xor_low _ _ even];rfl

def Located (td : TD) (o : Oracle) (i : Index) (x n h regBase : Nat) (s : MachineState) : Prop :=
  Layer td o i x n regBase s ∧ ∃ y, s.getReg .x27 = bv y ∧ y%8=0 ∧ y+32 ≤ 8192 ∧
    readBuffer s y 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)

theorem locate_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {x n p : Nat} {h : BitVec 6}
    (cov : covers p (scratchAt h (n-1)) = true) (lo : 1 ≤ h.toNat) (hi : h.toNat ≤ 4)
    (width : n = 2^(5-h.toNat)) (hx : x ≠ 0) (al : x%8=0) (lim : x+32*n ≤ 8192) :
    Stage lag lag o td (Layer td o i x n x) (Located td o i x n h.toNat x) p (p+5) [] := by
  intro s b fs pc pre _ stream _
  have ok : linearOK s (scratchAt h (n-1)) := by
    simp only [scratchAt,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (scratchAt h (n-1))
  let j := localIndex i h.toNat n
  let z := ((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 (n-1))) ^^^ signExtend12 1
  have nb : n ≤ 16 := by rw [width]; exact Nat.pow_le_pow_right (by decide) (by omega : 5-h.toNat ≤ 4)
  have val : z.toNat = j := by
    have lt : i.val < 16777216 := i.isLt
    unfold z
    rw [BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,pre.pick.idx,
      smallOff (by omega),bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
      Nat.shiftRight_eq_div_pow,width,Nat.and_two_pow_sub_one_eq_mod]
    unfold j localIndex
    rw [width];rfl
  have pointer : t.getReg .x27 = bv (x+32*j) := by
    change s.getReg .x26 + (z <<< (5 : Nat)) = _
    rw [pre.ready.base26 hx,shift5,val];exact BitVec.ofNat_add_ofNat _ _
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have post := pre.move st al lim (fun _ _ => rfl)
  obtain ⟨below,eq⟩ := local_address i lo hi width
  have lt : j < n := below
  have c := stream.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil,Located]
  refine ⟨pt,⟨post,x+32*j,pointer,by omega,by omega,?_⟩,
    ⟨st.rest,fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  rw [← eq]
  exact post.row j lt

/-- The same stage for any shift-and-mask locator. -/
theorem locate_stageL {lag : Nat} (o : Oracle) (td : TD) (i : Index) {x n p L : Nat} {h : BitVec 6}
    {code : List Instr} (lc : LocCode code h (n-1)) (ln : code.length = L)
    (cov : covers p code = true) (lo : 1 ≤ h.toNat) (hi : h.toNat ≤ 4)
    (width : n = 2^(5-h.toNat)) (hx : x ≠ 0) (al : x%8=0) (lim : x+32*n ≤ 8192) :
    Stage lag lag o td (Layer td o i x n x) (fun s => Located td o i x n h.toNat x s ∧
      s.getReg .x27 = bv (x+32*localIndex i h.toNat n)) p (p+L) [] := by
  intro s b fs pc pre _ stream room
  let t := seq s code
  let j := localIndex i h.toNat n
  let z := ((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 (n-1))) ^^^ signExtend12 1
  have nb : n ≤ 16 := by rw [width]; exact Nat.pow_le_pow_right (by decide) (by omega : 5-h.toNat ≤ 4)
  have val : z.toNat = j := by
    have lt : i.val < 16777216 := i.isLt
    unfold z
    rw [BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,pre.pick.idx,
      smallOff (by omega),bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
      Nat.shiftRight_eq_div_pow,width,Nat.and_two_pow_sub_one_eq_mod]
    unfold j localIndex
    rw [width];rfl
  have pointer : t.getReg .x27 = bv (x+32*j) := by
    rw [lc.ptr s]
    change s.getReg .x26 + (z <<< (5 : Nat)) = _
    rw [pre.ready.base26 hx,shift5,val];exact BitVec.ofNat_add_ofNat _ _
  have st : Stable s t := lc.stable s
  have post := pre.move st al lim (fun z _ => congrFun (lc.mem s) z)
  obtain ⟨below,eq⟩ := local_address i lo hi width
  have lt : j < n := below
  have c := stream.cursor
  apply (fixedStraight pc cov (lc.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil,← ln]
  have ts : StreamsL lag (seq s code) b fs :=
    stream.move (by simpa using room) (fun z _ => congrFun (lc.mem s) z)
      ⟨(lc.x15 s).trans c.fast,(lc.x22 s).trans c.slow,(lc.x23 s).trans c.used⟩ (lc.x24 s)
  refine ⟨pt,⟨⟨post,x+32*j,pointer,by omega,by omega,?_⟩,pointer⟩,
    ⟨st.rest,fun z _ _ => congrFun (lc.mem s) z⟩,ts⟩
  rw [← eq]
  exact post.row j lt

/-- The first locator folds the base and sibling flip into a single immediate. -/
theorem locate_stageK {lag p : Nat} (o : Oracle) (td : TD) (i : Index)
    (cov : covers p locOne = true) :
    Stage lag lag o td (Layer td o i 1024 16 0)
      (fun s => Located td o i 1024 16 1 0 s ∧
        s.getReg .x27 = bv (1024+32*localIndex i 1 16)) p (p+3) [] := by
  intro s b fs pc pre _ stream _
  let t := seq s locOne
  let j := localIndex i 1 16
  have pointer : t.getReg .x27 = bv (1024+32*j) := by
    have lt : i.val < 16777216 := i.isLt
    unfold t
    rw [locOne_ptr s pre.ready.base,pre.pick.idx,bv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.shiftRight_eq_div_pow,
      show (15:Nat) = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have st := locOne_stable s
  have post := pre.move st (by decide) (by decide) (fun _ _ => rfl)
  obtain ⟨below,eq⟩ := local_address i (h := 1) (n := 16) (by decide) (by decide) (by decide)
  have lt : j < 16 := below
  have c := stream.cursor
  apply (fixedStraight pc cov (locOne_ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil]
  refine ⟨pt,⟨⟨post,1024+32*j,pointer,by omega,by omega,?_⟩,pointer⟩,
    ⟨st.rest,fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  rw [← eq]
  exact post.row j lt

end C20B
