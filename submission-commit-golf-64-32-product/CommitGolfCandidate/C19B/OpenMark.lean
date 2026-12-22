import CommitGolfCandidate.C19B.OpenInit
import CommitGolfCandidate.GradedReference.TwoPermutationTranscript

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Every nonempty list of sorted indices marks precisely its cap ancestors.
A list of group numbers suffices for the count and resource arguments. -/
open GradedTwoPermutation.Sampling

abbrev w := BitVec.ofNat 64
def lvl (d n : Nat) := 2^(9-d) ≤ n ∧ n < 2*2^(9-d)
def lit (b : Bool) : BitVec 8 := if b then 1 else 0

def Marks (s : MachineState) (gs : List Nat) : Prop :=
  ∀ d n, d ≤ 9 → lvl d n → flag s n = lit (capIsMarked gs n d)

theorem lvl_lt {d n : Nat} (b : lvl d n) : n < 1024 := by
  have h : 2^(9-d) ≤ (512:Nat) := Nat.pow_le_pow_right (n := 2) (by decide) (show 9-d ≤ 9 by omega)
  exact lt_of_lt_of_le b.2 (by omega)

theorem hit_at (g d n : Nat) (lo : 512 ≤ g) (hi : g < 1024)
    (hd : d ≤ 9) (b : lvl d n) : hit 9 g n = (g/2^d == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,Bool.or_eq_true,beq_iff_eq]
  unfold lvl at b
  interval_cases d <;> norm_num at b ⊢ <;> omega

theorem insert_group {s t : MachineState} {gs : List Nat} {g : Nat}
    (lo : 512 ≤ g) (hi : g < 1024) (m : Marks s gs) (e : doneWalk s 9 g t) :
    Marks t (g::gs) := by
  intro d n hd b
  rw [e.2.2 _ (lvl_lt b),hit_at _ _ _ lo hi hd b,m _ _ hd b]
  simp only [capIsMarked,List.any_cons,lit]
  by_cases h : g / 2^d = n <;> simp [h]

structure Base (k : Nat) (s : MachineState) : Prop where
  trap : s.getReg .x9 = 8589934592
  out : s.getReg .x15 = 34359738368
  size : s.getReg .x16 = w k
  start : s.getReg .x18 = 17179869184
  loaded : Loaded s k

structure MarkInv (k j : Nat) (s : MachineState)  : Prop extends Base k s where
  tag : s.getReg .x3 = 1
  ptr : s.getReg .x1 = w (17179869184+8*j)
  left : s.getReg .x2 = w (17179869184+8*k)
  flags : ∃ gs, Marks s gs

theorem end_ptr (k : Nat) (lim : k ≤ 16777216) :
    (w k <<< (3 : Nat)) + w 17179869184 = w (17179869184+8*k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp only [w,BitVec.toNat_ofNat,two_pow_64,show (2:Nat)^3 = 8 by rfl]
  omega

theorem pcPut (s : MachineState) (x : Word) : (s.setPC x).pc = x := rfl
theorem begin_mark (d : TD) (p : Positions) (pos : 0 < p.card) (lim : p.card ≤ 16777216) :
    Seg (init d p) 7 0 (fun n => At 11 n ∧ MarkInv p.card 0 n) := by
  let s := init d p
  have pc : At 0 s := rfl
  have x16 : s.getReg .x16 = w p.card := rfl
  have x0 : s.getReg .x0 = 0#64 := rfl
  have nz : w p.card ≠ 0#64 := by
    intro e
    have h := congrArg BitVec.toNat e
    simp only [w,BitVec.toNat_ofNat,BitVec.toNat_zero,two_pow_64] at h; omega
  let u := s.setPC (s.pc+signExtend13 20)
  have fst : Seg s 1 0 (fun n => n = u) :=
    ord (i := .BNE .x16 .x0 20) pc rfl (by simp)
      (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x16,x0,
        bne_iff_ne,↓reduceIte,u]; rw [ite_eq_left nz]) rfl (by decide) rfl
  have hp : At 5 u := pc_branch pc (signExtend13 20) rfl rfl
  refine fst.bind (a := 6) (b := 0) ?_
  rintro _ rfl
  have v : linearOK u boot := by simp only [boot,linearOK,ordinaryStep,memoryArgumentsValid,
    memAccess,execInstrBr,instructionCycles,↓reduceIte,pcPut] <;> simp
  apply (straight hp boot_code v).imp
  rintro _ ⟨pc',rfl⟩
  refine ⟨pc',⟨⟨rfl,rfl,rfl,rfl,load_init d p⟩,rfl,rfl,?_,⟨[],?_⟩⟩⟩
  · change (w p.card <<< (3 : Nat)) + w 17179869184 = _
    exact end_ptr p.card lim
  intro e n he b
  change flag (init d p) n = _
  rw [clear_init _ _ _ (lvl_lt b)]
  rfl

theorem load_group {s : MachineState} {k j : Nat} (pc : At 11 s) (h : MarkInv k j s)
    (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 3 0 (fun v => At 14 v ∧ MarkInv k j v ∧
      512 ≤ regs v .x4 ∧ regs v .x4 < 1024) := by
  have ok : accessValid (s.getReg .x1 + signExtend12 0) 8 = true := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat] <;> omega
  have v : linearOK s load := by
    simp only [load,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,ok,↓reduceIte,pcPut] <;> simp
  apply (straight pc load_code v).imp
  rintro _ ⟨pc',rfl⟩
  refine ⟨pc',⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,?_⟩,?_⟩
  · obtain ⟨gs,g⟩ := h.flags; exact ⟨gs,g⟩
  have b := h.loaded j lt
  simp only [regs,seq,load,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),h.ptr,
    show signExtend12 0 = 0#64 by decide,BitVec.add_zero,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    show (15 : BitVec 6).toNat = 15 by decide,show (signExtend12 512).toNat = 512 by decide,
    Nat.shiftRight_eq_div_pow,two_pow_64]
  unfold w at *
  omega

end C19B.Op
