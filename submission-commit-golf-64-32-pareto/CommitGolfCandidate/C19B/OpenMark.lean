import CommitGolfCandidate.C19B.OpenInit
import CommitGolfCandidate.C19B.OpenWalkF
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

/-- Flags written by the opening's mark loop: the two lowest levels follow the groups,
the root flag is set (stored once before the loop), and the groups are leaf-level nodes. -/
def LowMarks (s : MachineState) (gs : List Nat) : Prop :=
  (∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)) ∧ flag s 1 = 1 ∧
  (∀ g ∈ gs, 512 ≤ g ∧ g < 1024) ∧ (∀ n, 2 ≤ n → n < 256 → flag s n = 0)

/-- Flags after the derivation block: the two lowest levels and the levels of the nodes 2..31
follow the groups. The flags of the nodes 32..255 are never stored. -/
def WideMarks (s : MachineState) (gs : List Nat) : Prop :=
  (∀ d n, d ≤ 8 → (d ≤ 1 ∨ 5 ≤ d) → lvl d n → flag s n = lit (capIsMarked gs n d)) ∧
  flag s 1 = 1 ∧ ∀ g ∈ gs, 512 ≤ g ∧ g < 1024

/-- The stored flags the scan reads: every level except the three that are read wide. -/
def WMarks (s : MachineState) (gs : List Nat) : Prop :=
  ∀ d n, d ≤ 9 → (d ≤ 1 ∨ 5 ≤ d) → lvl d n → flag s n = lit (capIsMarked gs n d)

/-- The loop's flags follow a list of at most `j` groups, which is not empty after an index. -/
def Short (j : Nat) (s : MachineState) : Prop :=
  ∃ gs, LowMarks s gs ∧ gs.length ≤ j ∧ (0 < j → gs ≠ [])

theorem hit_low (g d n : Nat) (lo : 512 ≤ g) (hi : g < 1024)
    (hd : d ≤ 1) (b : lvl d n) : hit 1 g n = (g/2^d == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,Bool.or_eq_true,beq_iff_eq]
  unfold lvl at b
  interval_cases d <;> norm_num at b ⊢ <;> omega

theorem insert_low {s t : MachineState} {gs : List Nat} {g : Nat}
    (lo : 512 ≤ g) (hi : g < 1024) (m : LowMarks s gs) (e : doneWalk s 1 g t) :
    LowMarks t (g::gs) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d n hd b
    rw [e.2.2 _ (lvl_lt b),hit_low _ _ _ lo hi hd b,m.1 _ _ hd b]
    simp only [capIsMarked,List.any_cons,lit]
    by_cases h : g / 2^d = n <;> simp [h]
  · rw [e.2.2 1 (by decide),m.2.1]; split <;> rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨lo,hi⟩
    · exact m.2.2.1 x hx
  · intro n h2 h3
    rw [e.2.2 n (by omega),m.2.2.2 n h2 h3]
    have : hit 1 g n = false := by
      simp only [hit,Bool.or_eq_false_iff,beq_eq_false_iff_ne]; omega
    rw [this]; rfl

/-- With at least one group the root flag agrees with the reference marking. -/
theorem WideMarks.marks {s : MachineState} {gs : List Nat} (m : WideMarks s gs) (ne : gs ≠ []) :
    WMarks s gs := by
  intro d n hd ok b
  by_cases h8 : d ≤ 8
  · exact m.1 d n h8 ok b
  · have d9 : d = 9 := by omega
    subst d9
    have n1 : n = 1 := by unfold lvl at b; norm_num at b; omega
    subst n1
    obtain ⟨g,gs',rfl⟩ := List.exists_cons_of_ne_nil ne
    have r := m.2.2 g (by simp)
    have on : capIsMarked (g::gs') 1 9 = true := by
      simp only [capIsMarked,List.any_cons,Bool.or_eq_true,beq_iff_eq]; left; omega
    rw [m.2.1,on]; rfl

structure Base (k : Nat) (s : MachineState) : Prop where
  trap : s.getReg .x9 = 4311744512
  out : s.getReg .x15 = 34359738368
  size : s.getReg .x16 = w k
  start : s.getReg .x18 = 17179869184
  loaded : Loaded s k

structure MarkInv (k j : Nat) (s : MachineState)  : Prop extends Base k s where
  tag : s.getReg .x3 = 1
  ptr : s.getReg .x1 = w (17179869184+8*j)
  left : s.getReg .x2 = w (17179869184+8*k)
  flags : ∃ gs, LowMarks s gs ∧ (0 < j → gs ≠ [])

theorem end_ptr (k : Nat) (lim : k ≤ 16777216) :
    (w k <<< (3 : Nat)) + w 17179869184 = w (17179869184+8*k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp only [w,BitVec.toNat_ofNat,two_pow_64,show (2:Nat)^3 = 8 by rfl]
  omega

theorem pcPut (s : MachineState) (x : Word) : (s.setPC x).pc = x := rfl

theorem Loaded.move {k : Nat} {s t : MachineState} (src : Loaded s k)
    (lim : k ≤ 16777216) (hi : high s t) : Loaded t k := by
  intro j lt
  unfold MachineState.getMem
  rw [hi _ (by rw [BitVec.toNat_ofNat,two_pow_64]; omega)]
  exact src j lt

/-- After the root store on the cleared flag area only the root flag is set. -/
theorem entry_low (d : TD) (p : Positions) {b t : MachineState}
    (same : ∀ n, n < 1024 → flag b n = flag (init d p) n)
    (hflag : ∀ n, n < 1024 → flag t n = if n = 1 then 1 else flag b n) : LowMarks t [] := by
  refine ⟨?_,?_,fun g hg => by simp at hg,?_⟩
  · intro e n he b'
    have two : 2 ≤ 2^(9-e) := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 9-e by omega)
      simpa using h
    have ne : n ≠ 1 := by unfold lvl at b'; omega
    rw [hflag n (lvl_lt b'),ite_eq_right ne,same n (lvl_lt b'),clear_init _ _ _ (lvl_lt b')]
    rfl
  · rw [hflag 1 (by decide),ite_eq_left rfl]
  · intro n h2 h3
    rw [hflag n (by omega),ite_eq_right (by omega),same n (by omega),clear_init _ _ _ (by omega)]

theorem begin_mark (d : TD) (p : Positions) (pos : 0 < p.card) (lim : p.card ≤ 16777216) :
    Seg (init d p) 8 0 (fun n => At 15 n ∧ MarkInv p.card 0 n ∧ Short 0 n) := by
  let s := init d p
  have pc : At 0 s := rfl
  have x16 : s.getReg .x16 = w p.card := rfl
  have x0 : s.getReg .x0 = 0#64 := rfl
  have nz : w p.card ≠ 0#64 := by
    intro e
    have h := congrArg BitVec.toNat e
    simp only [w,BitVec.toNat_ofNat,BitVec.toNat_zero,two_pow_64] at h; omega
  let u := s.setPC (s.pc+signExtend13 32)
  have fst : Seg s 1 0 (fun n => n = u) :=
    ord (i := .BNE .x16 .x0 32) pc rfl (by simp)
      (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,x16,x0,
        bne_iff_ne,↓reduceIte,u]; rw [ite_eq_left nz]) rfl (by decide) rfl
  have hp : At 8 u := pc_branch pc (signExtend13 32) rfl rfl
  refine fst.bind (a := 7) (b := 0) ?_
  rintro _ rfl
  have v : linearOK u boot := by simp only [boot,linearOK,ordinaryStep,memoryArgumentsValid,
    memAccess,execInstrBr,instructionCycles,↓reduceIte,pcPut] <;> simp
  refine (straight hp boot_code v).bind (a := 1) (b := 0) ?_
  rintro _ ⟨pb,rfl⟩
  obtain ⟨_,keep,hmem,hflag⟩ := root_once (s := seq u boot) rfl
  apply (straight pb rootE_code (rootE_ok rfl)).imp
  rintro _ ⟨pr,rfl⟩
  have low : LowMarks (seq (seq u boot) rootE) [] := entry_low d p (fun _ _ => rfl) hflag
  refine ⟨pr,⟨⟨(keep .x9).trans rfl,(keep .x15).trans rfl,(keep .x16).trans rfl,
    (keep .x18).trans rfl,(load_init d p).move lim hmem⟩,(keep .x3).trans rfl,
    (keep .x1).trans rfl,(keep .x2).trans ?_,⟨[],low,fun h => absurd h (lt_irrefl 0)⟩⟩,
    ⟨[],low,Nat.le_refl 0,fun h => absurd h (lt_irrefl 0)⟩⟩
  change (w p.card <<< (3 : Nat)) + w 17179869184 = _
  exact end_ptr p.card lim

theorem load_group {s : MachineState} {k j : Nat} (pc : At 15 s) (h : MarkInv k j s)
    (sh : Short j s) (lt : j < k) (lim : k ≤ 16777216) :
    Seg s 2 0 (fun v => At 17 v ∧ MarkInv k j v ∧ Short j v ∧ regs v .x4 < 512) := by
  have ok : accessValid (s.getReg .x1 + signExtend12 0) 8 = true := by
    rw [h.ptr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat] <;> omega
  have v : linearOK s loadF := by
    simp only [loadF,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,ok,↓reduceIte,pcPut] <;> simp
  apply (straight pc loadF_code v).imp
  rintro _ ⟨pc',rfl⟩
  refine ⟨pc',⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,?_⟩,?_,?_⟩
  · obtain ⟨gs,g,ne⟩ := h.flags; exact ⟨gs,g,ne⟩
  · obtain ⟨gs,g,le,ne⟩ := sh; exact ⟨gs,g,le,ne⟩
  have b := h.loaded j lt
  simp only [regs,seq,loadF,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),h.ptr,
    show signExtend12 0 = 0#64 by decide,BitVec.add_zero,BitVec.toNat_ushiftRight,
    show (15 : BitVec 6).toNat = 15 by decide,
    Nat.shiftRight_eq_div_pow,two_pow_64]
  unfold w at *
  omega

end C19B.Op
