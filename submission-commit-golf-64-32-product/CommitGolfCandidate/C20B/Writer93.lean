import CommitGolfCandidate.C20B.FrontStep
import CommitGolfCandidate.C20B.Copies
import CommitGolfCandidate.C20B.Cut93
import CommitGolfCandidate.C20B.Nodes93

/-! P93 writer (4863 → 4914), value level. The P93 writer is R1's (load at 4868, leaf field at
4873, internal field at 4896) except that the route at 4872 first branches to 4919, where ids
`< 128` (cap nodes `T_j`, `U_k`) take the new 256-bit copy `wide4` (4922 … 4931). -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem wide4_cut (o : Oracle) {s : MachineState} {a b u y : Nat} (pc : At 4922 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (sep : y+32 ≤ a) :
    FixedCut o s 9 9 0 (fun v => At 4931 v ∧ Copied (a+32) s v a b u y 32 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have ea : a%8=0 := aw.2.2
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s wide4 := wide4_ok c.fast src aw ⟨lim, al⟩
  have bound : a+32 < 2^64 := by omega
  have off0 (w : Nat) : bv w + signExtend12 0 = bv (w+0) := add_small _ 0 (by decide)
  have off8 (w : Nat) : bv w + signExtend12 8 = bv (w+8) := add_small _ 8 (by decide)
  have off16 (w : Nat) : bv w + signExtend12 16 = bv (w+16) := add_small _ 16 (by decide)
  have off24 (w : Nat) : bv w + signExtend12 24 = bv (w+24) := add_small _ 24 (by decide)
  have d0 : bv (y+8) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+16) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+24) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a+0) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a+8) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a+0) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a+8) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a+16) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s wide4) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,wide4,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  have code : covers 4922 wide4 = true := wide4_code
  apply (fixedStraight pc code ok).imp
  rintro _ ⟨pt,rfl⟩
  have keep : ∀ r, r ≠ .x1 → r ≠ .x15 → (seq s wide4).getReg r = s.getReg r := wide4_regs
  refine ⟨pt,⟨⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),keep _ (by decide) (by decide),?_⟩,
    keep _ (by decide) (by decide),
    ⟨wide4_fast c.fast,(keep _ (by decide) (by decide)).trans c.slow,(keep _ (by decide) (by decide)).trans c.used⟩,
    frame,?_⟩,keep _ (by decide) (by decide)⟩
  · rfl
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,wide4,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      off0,off8,off16,off24,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0, MachineState.getMem_setMem_ne d1,
      MachineState.getMem_setMem_ne d2, MachineState.getMem_setMem_ne d3,
      MachineState.getMem_setMem_ne d4, MachineState.getMem_setMem_ne d5,
      MachineState.getMem_setMem_ne d6, MachineState.getMem_setMem_ne d7,
      MachineState.getMem_setMem_ne d8, MachineState.getMem_setMem_ne d9,
      MachineState.getMem_setMem_ne d10, MachineState.getMem_setMem_ne d11]

/-! ### P93 semantics of the frontier fields -/

open GradedParent.P93 in
def capField93 (td : TD) (o : Oracle) (n : Nat) : Nat × Digest :=
  (capW93 n, nodes93 (sparse td) o.compression n)

/-- Height-17 nodes are stored narrow: 238 bits under `swapW23`. -/
theorem narrow93 (c : Compression) (T : DigestTape) {j : Nat} (lo : 128 ≤ j) (hi : j < 256) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.gradedHeap93 c T j)).toNat < 2^238 := by
  have size : LENGTH = 16777216 := rfl
  rw [GradedParent.P93.gradedHeap93, dif_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_pos (by omega : j < LENGTH / 2), if_pos (by omega : j < 524288)]
  unfold GradedParent.C2.T.Rows.narrowStore
  rw [GradedParent.C2.T.swapW23_involutive]
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    show (0 : BitVec 18).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_lt _ (by norm_num)

/-- Heights 15–16 are hardened to 230 bits. -/
theorem leaf93_fits (c : Compression) (T : DigestTape) {j : Nat} (lo : 256 ≤ j) (hi : j < 1024) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.gradedHeap93 c T j)).toNat < 2^230 := by
  have size : LENGTH = 16777216 := rfl
  rw [GradedParent.P93.gradedHeap93, dif_pos ⟨by omega, by omega⟩, if_pos ⟨lo, by omega⟩]
  unfold GradedParent.P93.hardParent93 GradedParent.P93.hardStore93
  rw [GradedParent.C2.T.swapW23_involutive, BitVec.toNat_ofNat]
  have hb : GradedParent.P93.b93 (hardIndex j) = 230 := by
    unfold hardIndex; split_ifs <;> first | rfl | omega
  rw [hb]
  refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
  unfold GradedParent.C2.T.low
  exact Nat.mod_lt _ (by positivity)

theorem capW93_lt128 {n : Nat} (h : n < 128) : GradedParent.P93.capW93 n = 256 := by
  unfold GradedParent.P93.capW93 GradedParent.P93.cw; rw [if_neg (by omega), if_neg (by omega)]
theorem capW93_mid {n : Nat} (h1 : 128 ≤ n) (h2 : n < 256) : GradedParent.P93.capW93 n = 192+46 := by
  unfold GradedParent.P93.capW93 GradedParent.P93.cw; rw [if_neg (by omega), if_pos h1]
theorem capW93_leaf {n : Nat} (h : 256 ≤ n) : GradedParent.P93.capW93 n = 192+38 := by
  unfold GradedParent.P93.capW93 GradedParent.P93.cw; rw [if_pos h]

/-- An honest height-17 frontier node fits 238 bits. -/
theorem top93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {n : Nat} (lo : 128 ≤ n) (hi : n < 256) :
    (GradedParent.C2.T.swapW23 (GradedParent.P93.nodes93 (sparse R.2) o.compression n)).toNat < 2^(192+46) := by
  rw [GradedParent.P93.read_node93 ok.2 n (by omega) (Or.inr (Or.inr (Or.inr lo)))
    (by unfold TagClass; omega), GradedParent.P93.heap93_high _ _ _ _ lo]
  exact narrow93 _ _ lo hi

/-! ### The three field kinds -/

theorem front_fieldK93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4896 s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (n1 : 128 ≤ n) (hn : n < 256)
    (src : s.getReg .x27 = bv (4311744512+32*n))
    (room : Room b (fs++[capField93 R.2 o n])) :
    Reaches o s (fun t => At 4913 t ∧ FrontK R.2 b len a (fs++[capField93 R.2 o n]) ns t) := by
  have hf := h.front
  unfold capField93 at room ⊢
  rw [capW93_mid n1 hn] at room ⊢
  apply (emitNI o .x16 pc internalN (by decide) (by decide) (by decide) h.k64 h.k110
    (fun _ st => st.x16) hf.stream room src (by omega) (by unfold proofBase;omega)
    (hf.stored.heap93 o.compression n (by omega)) (top93 ok n1 hn)).imp
  rintro v ⟨pv,st,sv,keep⟩
  exact ⟨pv,⟨hf.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),sv,
    st.x9.trans hf.trap,st.x20.trans hf.start,st.x21.trans hf.last,st.x25.trans hf.reported,
    hf.data.move lo lim (fun z _ hi => keep z hi)⟩,st.x11.trans h.k64,st.x12.trans h.k256,st.x14.trans h.mask,
    st.x13.trans h.k103,st.x16.trans h.k110⟩

theorem front_fieldM93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4873 s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (ge : 256 ≤ n) (hn : n < 1024)
    (src : s.getReg .x27 = bv (4311744512+32*n))
    (room : Room b (fs++[capField93 R.2 o n])) :
    Reaches o s (fun t => At 4891 t ∧ FrontK R.2 b len a (fs++[capField93 R.2 o n]) ns t) := by
  have hf := h.front
  have read := hf.stored.heap93 o.compression n (by omega)
  have fit := mask48_fit (r := 38) (by decide) (by decide) (by omega) read
    (GradedParent.P93.read_low93 ok.2 n (by omega) (Or.inr (Or.inr (Or.inr (by omega)))))
    (by rw [GradedParent.P93.heap93_high _ _ _ _ (by omega)]; exact leaf93_fits _ _ ge hn)
  unfold capField93 at room ⊢
  rw [capW93_leaf ge] at room ⊢
  refine (emitMI o .x13 (lag := 0) pc leafK (by decide) (by decide) (by decide) (by decide) (by decide)
    h.k64 h.k103 (fun _ st => st.x13) hf.stream
    room src (by omega) (by unfold proofBase;omega) read (by rw [h.mask]; exact fit)).bind ?_
  rintro v ⟨pv,st,sv,keep⟩
  have valid : linearOK v bumpF := by
    simp only [bumpF,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have c := sv.cursor
  have big : 24 ≤ fastEnd (fs++[(192+38,GradedParent.P93.nodes93 (sparse R.2) o.compression n)]) := by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have fast : v.getReg .x15 + signExtend12 24 =
      bv (fastEnd (fs++[(192+38,GradedParent.P93.nodes93 (sparse R.2) o.compression n)])) :=
    (congrArg (· + signExtend12 24) c.fast).trans
      ((add_small _ 24 (by decide)).trans (congrArg bv (Nat.sub_add_cancel big)))
  apply (fixedStraight pv leafBump valid).reaches.imp
  rintro _ ⟨pw,rfl⟩
  exact ⟨pw,⟨hf.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),
    ⟨sv.fast,sv.slow,sv.carry,fast,c.slow,c.used⟩,
    st.x9.trans hf.trap,st.x20.trans hf.start,st.x21.trans hf.last,st.x25.trans hf.reported,
    hf.data.move lo lim (fun z _ hi => keep z hi)⟩,st.x11.trans h.k64,st.x12.trans h.k256,st.x14.trans h.mask,
    st.x13.trans h.k103,st.x16.trans h.k110⟩

theorem front_wide93 {o : Oracle} {R : Published} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4922 s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (hn : n < 128)
    (src : s.getReg .x27 = bv (4311744512+32*n))
    (room : Room b (fs++[capField93 R.2 o n])) :
    Reaches o s (fun t => At 4931 t ∧ FrontK R.2 b len a (fs++[capField93 R.2 o n]) ns t) := by
  have hf := h.front
  have aw := room.left.fast
  have low := aw.1
  have c : Cursor (fastEnd fs) (slowEnd b fs) ((slowBits fs).length % 64) s := hf.stream.cursor
  have read := hf.stored.heap93 o.compression n (by omega)
  unfold capField93 at room ⊢
  rw [capW93_lt128 hn] at room ⊢
  apply (wide4_cut o pc c src (by omega) (by omega) aw (by omega)).reaches.imp
  rintro v ⟨pv,cp,_⟩
  have sv : Streams v b (fs++[(8*32,GradedParent.P93.nodes93 (sparse R.2) o.compression n)]) :=
    cp.streams hf.stream (by omega) (by decide) room (fun k hk => by
      rw [← read]; exact (read_digest_word _ _ _ (by omega) (by omega)).symm)
  have keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z :=
    fun z hz => cp.keep z (Or.inl (by unfold proofBase at hz; omega))
  have st := cp.stable
  exact ⟨pv,⟨hf.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),sv,
    st.x9.trans hf.trap,st.x20.trans hf.start,st.x21.trans hf.last,st.x25.trans hf.reported,
    hf.data.move lo lim (fun z _ hi => keep z hi)⟩,st.x11.trans h.k64,st.x12.trans h.k256,st.x14.trans h.mask,
    st.x13.trans h.k103,st.x16.trans h.k110⟩

/-! ### Route, loop -/

theorem FrontK.seq4 {td : TD} {b len a : Nat} {fs : Fields} {ns : List Nat} {s : MachineState}
    (h : FrontK td b len a fs ns s) (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) : FrontK td b len a fs ns (seq s [.ADDI .x4 .x0 128]) := by
  have hf := h.front
  have c := hf.stream.cursor
  exact ⟨⟨hf.stored,⟨hf.stream.fast,hf.stream.slow,hf.stream.carry,c.fast,c.slow,c.used⟩,
    hf.trap,hf.start,hf.last,hf.reported,hf.data.move lo lim (fun _ _ _ => rfl)⟩,h.k64,h.k256,h.mask,h.k103,h.k110⟩

set_option maxRecDepth 65536 in
theorem front_route93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4872 s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (hn : n < 1024)
    (key : (s.getReg .x26).toNat = n)
    (src : s.getReg .x27 = bv (4311744512+32*n))
    (room : Room b (fs++[capField93 R.2 o n])) :
    Reaches o s (fun t => (At 4891 t ∨ At 4913 t ∨ At 4931 t) ∧
      FrontK R.2 b len a (fs++[capField93 R.2 o n]) ns t) := by
  have cond : (s.getReg .x26).ult (s.getReg .x12) = true ↔ n < 256 := by
    rw [BitVec.ult_iff_toNat_lt,key,h.k256];rfl
  by_cases lt : n < 256
  · let u := s.setPC (s.pc+signExtend13 188)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x12 188) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4919 u := pc_branch pc (signExtend13 188) rfl rfl
    refine branch.reaches.bind ?_
    rintro _ rfl
    have v4 : linearOK u [.ADDI .x4 .x0 128] := by
      simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    refine (fixedStraight pu (show covers 4919 [.ADDI .x4 .x0 128] = true by decide +kernel) v4).reaches.bind ?_
    rintro _ ⟨pv,rfl⟩
    let v := seq u [.ADDI .x4 .x0 128]
    have hv : FrontK R.2 b len a fs ns v := (h.pc _).seq4 lo lim
    have x26 : v.getReg .x26 = s.getReg .x26 := rfl
    have x27 : v.getReg .x27 = s.getReg .x27 := rfl
    have x4 : v.getReg .x4 = 128#64 := rfl
    have cond2 : (v.getReg .x26).ult (v.getReg .x4) = true ↔ n < 128 := by
      rw [BitVec.ult_iff_toNat_lt,x26,key,x4];rfl
    by_cases small : n < 128
    · let q := v.setPC (v.pc+signExtend13 8)
      have br2 : FixedCut o v 1 1 0 (· = q) := fixedOrd (i := .BLTU .x26 .x4 8) pv rfl
        (by simp) (t := q) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
          execInstrBr,cond2,small,↓reduceIte,q])
      have pq : At 4922 q := pc_branch pv (signExtend13 8) rfl rfl
      refine br2.reaches.bind ?_
      rintro _ rfl
      apply (front_wide93 pq (hv.pc _) lo lim small (by rw [MachineState.getReg_setPC,x27]; exact src) room).imp
      rintro t ⟨pt,ht⟩
      exact ⟨Or.inr (Or.inr pt),ht⟩
    · let q := v.setPC (v.pc+4)
      have br2 : FixedCut o v 1 1 0 (· = q) := fixedOrd (i := .BLTU .x26 .x4 8) pv rfl
        (by simp) (t := q) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
          execInstrBr,cond2,small,↓reduceIte,q])
      have pq : At 4921 q := pc_next pv (by decide)
      refine br2.reaches.bind ?_
      rintro _ rfl
      let j := q.setPC (q.pc + signExtend21 2097052)
      refine (fixedOrd (i := .JAL .x0 2097052) pq rfl (by simp) (t := j) rfl).reaches.bind ?_
      rintro _ rfl
      have pj : At 4896 j := pc_branch pq (signExtend21 2097052) rfl (by decide +kernel)
      apply (front_fieldK93 ok pj ((hv.pc _).pc _) lo lim (by omega) lt
        (by rw [MachineState.getReg_setPC,MachineState.getReg_setPC,x27]; exact src) room).imp
      rintro t ⟨pt,ht⟩
      exact ⟨Or.inr (Or.inl pt),ht⟩
  · let u := s.setPC (s.pc+4)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x12 188) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4873 u := pc_next pc (by decide)
    refine branch.reaches.bind ?_
    rintro _ rfl
    apply (front_fieldM93 ok pu (h.pc _) lo lim (by omega) hn src room).imp
    rintro v ⟨pv,hv⟩
    exact ⟨Or.inl pv,hv⟩

set_option maxRecDepth 65536 in
theorem front_again93 (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4891 s ∨ At 4913 s ∨ At 4931 s) (h : FrontK td b len a fs (n::ns) s)
    (lim : a+2*(ns.length+1) ≤ 8704) :
    Reaches o s (fun t => At 4868 t ∧ FrontK td b len a fs (n::ns) t) := by
  rcases pc with pc | pc | pc
  · exact front_again o (Or.inl pc) h lim
  · exact front_again o (Or.inr pc) h lim
  have hf := h.front
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [hf.start,hf.last,List.length_cons]
    exact address_ne (by omega) (by omega) (by omega)
  have nb : (s.getReg .x20 != s.getReg .x21) = true := by simpa using ne
  let u := s.setPC (s.pc+signExtend13 7940)
  apply (fixedOrd (o := o) (i := .BNE .x20 .x21 7940) pc rfl (by simp) (t := u)
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,u])).reaches.imp
  rintro _ rfl
  exact ⟨pc_branch pc (signExtend13 7940) rfl (by decide +kernel),h.pc _⟩

set_option maxRecDepth 65536 in
theorem front_done93 (o : Oracle) {td : TD} {b len a : Nat} {fs : Fields}
    {s : MachineState} (pc : At 4891 s ∨ At 4913 s ∨ At 4931 s) (h : FrontK td b len a fs [] s) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b fs ∧ t.getReg .x25 = bv len) := by
  rcases pc with pc | pc | pc
  · exact front_done o (Or.inl pc) h
  · exact front_done o (Or.inr pc) h
  have hf := h.front
  have eq : s.getReg .x20 = s.getReg .x21 := hf.start.trans (by rw [hf.last]; rfl)
  have nb : (s.getReg .x20 != s.getReg .x21) = false := by simp [eq]
  let u := s.setPC (s.pc+4)
  have pu : At 4932 u := pc_next pc (by decide)
  refine (fixedOrd (o := o) (i := .BNE .x20 .x21 7940) pc rfl (by simp) (t := u)
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
      Bool.false_eq_true,↓reduceIte,u])).reaches.bind ?_
  rintro _ rfl
  apply (fixedOrd (i := .JAL .x0 2097080) pu rfl (by simp)
    (t := u.setPC (u.pc + signExtend21 2097080)) rfl).reaches.imp
  rintro _ rfl
  have dest : tgt 4932 (signExtend21 (2097080 : BitVec 21)).toNat = some 4914 := by decide +kernel
  refine ⟨pc_branch pu (signExtend21 2097080) rfl dest,
    ((hf.pc (s.pc+4)).pc (u.pc + signExtend21 2097080)).stream,?_⟩
  rw [MachineState.getReg_setPC, MachineState.getReg_setPC]; exact hf.reported

theorem front_loopK93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4868 s) (h : FrontK R.2 b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*(ns.length+1) ≤ 8704)
    (bounded : ∀ k ∈ n::ns, k < 1024) (room : Room b (fs ++ (n::ns).map (capField93 R.2 o))) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b (fs ++ (n::ns).map (capField93 R.2 o)) ∧
      t.getReg .x25 = bv len) := by
  induction ns generalizing s fs a n with
  | nil =>
    rw [List.map_cons,List.map_nil] at room ⊢
    refine (front_loadK o pc h lo even lim).bind ?_
    rintro v ⟨pv,hv,key,src⟩
    refine (front_route93 ok pv hv (by omega) (by simp at lim ⊢; omega)
      (bounded n (by simp)) key src room).bind ?_
    rintro t ⟨pt,ht⟩
    exact front_done93 o pt ht
  | cons k ks ih =>
    rw [List.length_cons] at lim
    rw [List.map_cons,← List.singleton_append,← List.append_assoc] at room ⊢
    refine (front_loadK o pc h lo even (by simp; omega)).bind ?_
    rintro v ⟨pv,hv,key,src⟩
    refine (front_route93 ok pv hv (by omega) (by simp; omega)
      (bounded n (by simp)) key src room.left).bind ?_
    rintro t ⟨pt,ht⟩
    refine (front_again93 o pt ht (by omega)).bind ?_
    rintro z ⟨pz,hz⟩
    exact ih pz hz (by omega) (by omega) (by omega) (fun j hj => bounded j (by simp at hj ⊢; tauto)) room

theorem front_loop93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches93 o m salts R) {b len a : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4863 s) (h : Front R.2 b len a fs ns s)
    (mask : s.getReg .x14 = tagMask) (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*ns.length ≤ 8704)
    (bounded : ∀ n ∈ ns, n < 1024) (room : Room b (fs ++ ns.map (capField93 R.2 o))) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b (fs ++ ns.map (capField93 R.2 o)) ∧
      t.getReg .x25 = bv len) := by
  cases ns with
  | nil =>
    have eq : s.getReg .x20 = s.getReg .x21 := h.start.trans h.last.symm
    let u := s.setPC (s.pc + signExtend13 204)
    have step : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BEQ .x20 .x21 204) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,eq,beq_self_eq_true,↓reduceIte,u])
    apply step.reaches.imp
    rintro _ rfl
    rw [List.map_nil,List.append_nil]
    exact ⟨pc_branch pc (signExtend13 204) rfl rfl,(h.pc _).stream,h.reported⟩
  | cons n ns =>
    rw [List.length_cons] at lim
    refine (front_enter o pc h mask lo lim).bind ?_
    rintro v ⟨pv,hv⟩
    exact front_loopK93 ok pv hv lo even lim bounded room

/-! ### The writer cut -/

theorem widths_le_len (g : Nat → Nat) (B : Nat) :
    ∀ fs : Fields, (∀ f ∈ fs, g f.1 ≤ B) → widths g fs ≤ B * fs.length
  | [], _ => by simp [widths]
  | f :: fs, h => by
    have ih := widths_le_len g B fs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hf := h f List.mem_cons_self
    simp only [widths, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one]; omega

theorem fields93_width {o : Oracle} {td : TD} {p : Positions} :
    ∀ f ∈ fields93 o td p, f.1 ≤ 256 := by
  intro f hf
  unfold fields93 at hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    unfold GradedParent.P93.record93 at hi
    rcases List.mem_cons.mp hi with e | e
    · rw [e]; norm_num
    · obtain ⟨l, _, e⟩ := List.mem_map.mp e
      rw [← e]; unfold GradedParent.P93.levelWidth93; dsimp only; split_ifs <;> omega
  · obtain ⟨n, _, e⟩ := List.mem_map.mp h
    rw [← e]; unfold GradedParent.P93.capW93 GradedParent.P93.cw; dsimp only; split_ifs <;> omega

theorem records93_length (o : Oracle) (td : TD) (p : Positions) :
    (records93 o td p).length = 16 * p.card := by
  unfold records93
  rw [List.length_flatMap]
  have e : ∀ i : {x // x ∈ p}, (GradedParent.P93.record93 (sparse td) o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) i.val).length = 16 := by
    intro i; simp [GradedParent.P93.record93]
  simp only [e, List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_sort, Finset.card_attach]
  ring

theorem room93 (o : Oracle) (td : TD) (p : Positions)
    (cnt : (GradedParent.P93.capFrontier655 (sortedGroups p)).length ≤ 256) :
    Room (slowBase (fields93 o td p)) (fields93 o td p) ∧ (encodeFields (fields93 o td p)).length < 2^64 := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have len : (fields93 o td p).length ≤ 16*16777216 + 256 := by
    have e : (fields93 o td p).length = (records93 o td p).length +
        (GradedParent.P93.capFrontier655 (sortedGroups p)).length := by
      unfold fields93 records93; simp
    rw [e, records93_length]; omega
  have w1 := widths_le_len (· / 64) 4 (fields93 o td p) (fun f hf => by
    have := fields93_width f hf; show f.1 / 64 ≤ 4; omega)
  have w2 := widths_le_len (· % 64) 63 (fields93 o td p) (fun f hf => by
    show f.1 % 64 ≤ 63; omega)
  have sl : (slowBits (fields93 o td p)).length = widths (· % 64) (fields93 o td p) :=
    (sections _).2
  refine ⟨⟨(fast_cursor _).le, ?_, ?_⟩, ?_⟩
  · unfold slowBase proofBase; omega
  · rw [slowEnd, cursorAt, sl]; unfold slowBase proofBase; omega
  · rw [encode_len]; omega

theorem finish_front93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) {p : Positions} {s : MachineState}
    (pre : AtFront93 r.2 o p s) : Reaches o s (fun t => ReadyToFlush t (fields93 o r.2 p)) := by
  obtain ⟨pc,h,mask,cnt⟩ := pre
  obtain ⟨room,size⟩ := room93 o r.2 p cnt
  apply (front_loop93 ok pc h mask le_rfl (by decide) (by omega)
    (fun n hn => (GradedParent.P93.frontier655_range (sortedGroups p) n hn).2.1) room).imp
  rintro t ⟨pt,st,len⟩
  refine ⟨pt,st,room.slow,?_⟩
  rw [len,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]

/-- **WriterCut93, proved.** -/
theorem writer_cut93 : WriterCut93 :=
  fun _ _ _ _ ok _ _ _ h => finish_front93 ok h

/-- **Hole 1 now needs only the record loop.** -/
theorem open_meaning93_of_records (rc : RecordsCut93) : OpenMeaning93 :=
  open_meaning93_of_cuts rc writer_cut93

end C20B
