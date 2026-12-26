import CommitGolfCandidate.ReconstructedYLeafSlot

/-! # Lane Y leaf: the tile loop

Tile `t` (words 8429..53524) covers leaves `2048t .. 2048t+2047`: `headOps`, phase A (2048 slots,
`aStep`), `midOps`, phase B (2048 slots, `bStep`) and `tailOps`; words 53525..53527 count `x20` down
and jump back. `TileAt` is the invariant at word 8429, `AAt`/`BAt` the invariants inside the phases.
A tile takes 4 + 6*2048 + 3 + 32800 + 1 = 45,096 steps plus the 3 (last tile: 2) latch steps. -/

namespace CommitGolfCandidate.Reconstruction.YLeafTile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype (Memory Words window writeWindow writeWord)
open LeafModel LeafContent CommitWindows CommitBlocks CommitSetup YLeafBits YLeafExec YLeafSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem idx_lt (i : Index) : i.val < 2^24 := i.isLt

private theorem lims (j : Nat) (hj : j < 2^24) :
    512 + 32*j + 32 ≤ heapBase ∧ heapBase + 4*j + 25 < SaltTable.base := by
  unfold heapBase SaltTable.base; omega

private theorem ofNat_step (a k b : Nat) (h : a + k = b) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 b := by
  rw [← h, BitVec.ofNat_add]

/-! ## Memory invariants inside a tile -/

/-- Phase A of the tile starting at leaf `b` has finished the slots below `j`. -/
structure AMem (o : Oracle) (k : SaltTable.Key) (msg : Message) (b j : Nat) (mem : Memory) : Prop where
  future : ∀ i : Index, j ≤ i.val → window mem (entryStart i) = messageWords msg i
  done : ∀ i : Index, b ≤ i.val → i.val < j → AData o msg mem i
  past : ∀ i : Index, i.val < b → window mem (location i) = markedReply (lastReply o k msg i)
  parents : ∀ w, 4294971424 ≤ 8*w → w < heapBase → mem w = 0
  header : SaltTable.Region mem k

/-- Phase B of the tile starting at leaf `b` has finished the slots below `j`. -/
structure BMem (o : Oracle) (k : SaltTable.Key) (msg : Message) (b j : Nat) (mem : Memory) : Prop where
  future : ∀ i : Index, b + 2048 ≤ i.val → window mem (entryStart i) = messageWords msg i
  todo : ∀ i : Index, j ≤ i.val → i.val < b + 2048 → AData o msg mem i
  past : ∀ i : Index, i.val < j → window mem (location i) = markedReply (lastReply o k msg i)
  parents : ∀ w, 4294971424 ≤ 8*w → w < heapBase → mem w = 0
  header : SaltTable.Region mem k

theorem AMem.start {o : Oracle} {k : SaltTable.Key} {msg : Message} {b : Nat} {mem : Memory}
    (pre : Prefix o k msg b mem) : AMem o k msg b b mem :=
  ⟨pre.future,fun _ _ h' => absurd h' (by omega),pre.past,pre.parents,pre.header⟩

theorem AMem.next {o : Oracle} {k : SaltTable.Key} {msg : Message} {b j : Nat} {m : Model}
    (pre : AMem o k msg b j m.mem) (hj : j < 2^24) :
    AMem o k msg b (j+1) (aStep o m j).mem := by
  have lim := lims j hj
  have frame (w : Nat) (h : w + 2 < 512 + 32*j ∨ 512 + 32*j + 6 ≤ w) : (aStep o m j).mem w = m.mem w :=
    aStep_frame o m j w (by unfold ent; omega)
  refine ⟨fun i hi => ?_,fun i lo hi => ?_,fun i hi => ?_,fun w lo hi => ?_,?_⟩
  · refine Eq.trans ?_ (pre.future i (by omega))
    funext t
    exact frame (512 + 32*i.val + t.val) (Or.inr (by omega))
  · by_cases e : i.val = j
    · have entry := pre.future i (by omega)
      rw [← e]
      exact aStep_data o msg m i entry
    · exact (pre.done i lo (by omega)).frame (fun w l h => frame w (Or.inl (by unfold ent at l h; omega)))
  · refine Eq.trans ?_ (pre.past i hi)
    funext t
    have := t.isLt
    exact frame (heapBase + 4*i.val + t.val) (Or.inr (by omega))
  · exact (frame w (Or.inr (by omega))).trans (pre.parents w lo hi)
  · intro i
    have ilt := idx_lt i
    rw [frame (SaltTable.base+2*i.val) (Or.inr (by omega)),frame (SaltTable.base+2*i.val+1) (Or.inr (by omega))]
    exact pre.header i

theorem AMem.finish {o : Oracle} {k : SaltTable.Key} {msg : Message} {b : Nat} {mem : Memory}
    (pre : AMem o k msg b (b+2048) mem) : BMem o k msg b b mem :=
  ⟨pre.future,fun i lo hi => pre.done i lo hi,pre.past,pre.parents,pre.header⟩

theorem BMem.next {o : Oracle} {k : SaltTable.Key} {msg : Message} {b j : Nat} {m : Model}
    (pre : BMem o k msg b j m.mem) (hj : j < b + 2048) (hjl : j < 2^24)
    (tagA : m.reg .x23 = BitVec.ofNat 64 j) (tagB : m.reg .x24 = BitVec.ofNat 64 (j/256))
    (tagC : m.reg .x25 = BitVec.ofNat 64 (j/65536)) :
    BMem o k msg b (j+1) (bStep o m j).mem := by
  have lim := lims j hjl
  rw [bStep_mem]
  have frame (w : Nat) (h : (512 + 32*j + 8 ≤ w ∧ w < heapBase + 4*j) ∨ heapBase + 4*j + 25 ≤ w) :
      (bHash o m j).mem w = m.mem w :=
    bHash_frame o m j w (by unfold ent; omega) (by unfold ent; omega) (by unfold ent; omega)
      (by unfold ent; omega) (by unfold loc; omega)
  refine ⟨fun i hi => ?_,fun i lo hi => ?_,fun i hi => ?_,fun w lo hi => ?_,?_⟩
  · refine Eq.trans ?_ (pre.future i hi)
    funext t
    have := t.isLt
    have li := lims i.val (idx_lt i)
    exact frame (512 + 32*i.val + t.val) (Or.inl ⟨by omega,by omega⟩)
  · have li := lims i.val (idx_lt i)
    exact (pre.todo i (by omega) hi).frame (fun w l h =>
      frame w (Or.inl ⟨by unfold ent at l; omega,by unfold ent at h; omega⟩))
  · by_cases e : i.val = j
    · have same : i = ⟨j,hjl⟩ := Fin.ext e
      subst same
      exact bHash_window o k msg m ⟨j,hjl⟩ (pre.todo ⟨j,hjl⟩ (Nat.le_refl j) hj) pre.header tagA tagB tagC
    · refine Eq.trans ?_ (pre.past i (by omega))
      funext t
      have := t.isLt
      exact frame (heapBase + 4*i.val + t.val) (Or.inl ⟨by omega,by omega⟩)
  · exact (frame w (Or.inl ⟨by omega,by omega⟩)).trans (pre.parents w lo hi)
  · intro i
    have ilt := idx_lt i
    rw [frame (SaltTable.base+2*i.val) (Or.inr (by omega)),frame (SaltTable.base+2*i.val+1) (Or.inr (by omega))]
    exact pre.header i

theorem BMem.finish {o : Oracle} {k : SaltTable.Key} {msg : Message} {b : Nat} {mem : Memory}
    (pre : BMem o k msg b (b+2048) mem) : Prefix o k msg (b+2048) mem :=
  ⟨pre.future,pre.past,pre.parents,pre.header⟩

/-! ## Register invariants -/

/-- The registers at the start of tile `t` (besides the tile counter `x20`). -/
structure TileRegs (m : Model) (t : Nat) : Prop where
  mode : m.reg .x5 = 0
  ones : m.reg .x17 = -1
  stride : m.reg .x21 = 524288
  step : m.reg .x22 = 4096
  base : m.reg .x9 = BitVec.ofNat 64 (4032 + 524288*t)
  table : m.reg .x8 = BitVec.ofNat 64 (8*SaltTable.base+2048+4096*(2048*t/256))
  heap : m.reg .x19 = BitVec.ofNat 64 (8*heapBase+2048+4096*(2048*t/128))
  tagA : m.reg .x23 = BitVec.ofNat 64 (2048*t)
  tagB : m.reg .x24 = BitVec.ofNat 64 (2048*t/256)

theorem TileRegs.frame {m n : Model} {t : Nat} (h : TileRegs m t)
    (f : ∀ x : Reg, x ≠ .x10 → x ≠ .x12 → x ≠ .x11 → x ≠ .x13 → x ≠ .x25 → n.reg x = m.reg x) :
    TileRegs n t :=
  ⟨(f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.mode,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ones,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stride,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.step,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.table,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.heap,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tagA,
   (f _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tagB⟩

theorem TileRegs.count {m : Model} {t : Nat} (h : TileRegs m t) (v : Word) : TileRegs (m.set .x20 v) t :=
  ⟨h.mode,h.ones,h.stride,h.step,h.base,h.table,h.heap,h.tagA,h.tagB⟩

structure TileAt (o : Oracle) (k : SaltTable.Key) (msg : Message) (t : Nat) (st : MachineState) (m : Model) :
    Prop where
  fits : Fits st m
  pc : st.pc = addr 8429
  regs : TileRegs m t
  tiles : m.reg .x20 = BitVec.ofNat 64 (8192 - t)
  pre : Prefix o k msg (2048*t) m.mem

structure AAt (o : Oracle) (k : SaltTable.Key) (msg : Message) (t s : Nat) (st : MachineState) (m : Model) :
    Prop where
  fits : Fits st m
  pc : st.pc = addr (LeafCode.aStart s)
  regs : TileRegs m t
  tiles : m.reg .x20 = BitVec.ofNat 64 (8192 - t)
  tagC : m.reg .x25 = BitVec.ofNat 64 (2048*t/65536)
  ptr : m.reg .x10 = wordAddress (ent (2048*t+s) - 8)
  len : m.reg .x11 = 64
  kind : m.reg .x13 = 0
  mem : AMem o k msg (2048*t) (2048*t+s) m.mem

/-- The registers that stay fixed through phase B. -/
structure KeepB (m : Model) (t : Nat) : Prop where
  stride : m.reg .x21 = 524288
  step : m.reg .x22 = 4096
  base : m.reg .x9 = BitVec.ofNat 64 (4032 + 524288*t)
  tiles : m.reg .x20 = BitVec.ofNat 64 (8192 - t)
  tagC : m.reg .x25 = BitVec.ofNat 64 (2048*t/65536)

structure BAt (o : Oracle) (k : SaltTable.Key) (msg : Message) (t s : Nat) (st : MachineState) (m : Model) :
    Prop where
  fits : Fits st m
  pc : st.pc = addr (LeafCode.bStart s)
  keep : KeepB m t
  regs : BRegs m (2048*t+s)
  tagA : m.reg .x23 = BitVec.ofNat 64 (2048*t+s)
  tagB : m.reg .x24 = BitVec.ofNat 64 ((2048*t+s)/256)
  mem : BMem o k msg (2048*t) (2048*t+s) m.mem

/-! ## Phase A -/

theorem AAt.next {o : Oracle} {k : SaltTable.Key} {msg : Message} {t s : Nat} {st : MachineState} {m : Model}
    (h : AAt o k msg t s st m) (ht : t < 8192) (hs : s < 2048) :
    ∃ st', CommitExact.Segment o im 6 st st' ∧ AAt o k msg t (s+1) st' (aStep o m (2048*t+s)) := by
  have hj : 2048*t+s < 2^24 := by omega
  have exec := aExec o m (2048*t+s) hj h.ptr h.regs.mode h.len h.kind
  have cert := LeafCode.phaseA_verified ⟨s,hs⟩
  change LeafCode.goodA s = true at cert
  simp only [LeafCode.goodA,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨st',seg,fits,pc⟩ := exec (LeafCode.aStart s) cert.1 st h.fits h.pc
  have keep (x : Reg) (a : x ≠ .x10) (b : x ≠ .x12) := aStep_reg o m (2048*t+s) x a b
  refine ⟨st',seg,⟨fits,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact pc.trans (congrArg addr (show 8433+6*s+6 = 8433+6*(s+1) by omega))
  · exact h.regs.frame (fun x a b _ _ _ => keep x a b)
  · exact (keep _ (by decide) (by decide)).trans h.tiles
  · exact (keep _ (by decide) (by decide)).trans h.tagC
  · rw [aStep_x10]
    exact congrArg wordAddress (by unfold ent; omega)
  · exact (keep _ (by decide) (by decide)).trans h.len
  · exact (keep _ (by decide) (by decide)).trans h.kind
  · exact h.mem.next hj

theorem phaseA {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : AAt o k msg t 0 st m) (ht : t < 8192) :
    ∀ s ≤ 2048, ∃ st' m', CommitExact.Segment o im (6*s) st st' ∧ AAt o k msg t s st' m' := by
  intro s hs
  induction s with
  | zero => exact ⟨st,m,CommitExact.empty _ _ _,h⟩
  | succ s ih =>
    obtain ⟨st1,m1,seg1,h1⟩ := ih (by omega)
    obtain ⟨st2,seg2,h2⟩ := h1.next ht (by omega)
    refine ⟨st2,_,?_,h2⟩
    rw [show 6*(s+1) = 6*s+6 by omega]
    exact CommitExact.compose seg1 seg2

/-! ## Phase B -/

theorem BAt.next {o : Oracle} {k : SaltTable.Key} {msg : Message} {t s : Nat} {st : MachineState} {m : Model}
    (h : BAt o k msg t s st m) (ht : t < 8192) (hs : s < 2048) :
    ∃ st', CommitExact.Segment o im (LeafCode.bStart (s+1) - LeafCode.bStart s) st st' ∧
      BAt o k msg t (s+1) st' (bStep o m (2048*t+s)) := by
  have hj : 2048*t+s < 2^24 := by omega
  have slot : (2048*t+s)%2048 = s := by omega
  have exec := bExec o m (2048*t+s) hj h.regs
  rw [slot] at exec
  have cert := LeafCode.phaseB_verified ⟨s,hs⟩
  change LeafCode.goodB s = true at cert
  simp only [LeafCode.goodB,Bool.and_eq_true,decide_eq_true_eq] at cert
  have nextB : LeafCode.bStart s + (LeafCode.bBody s).length = LeafCode.bStart (s+1) := by
    rw [cert.2]
    split
    · rename_i last
      have : s = 2047 := by omega
      subst this
      rfl
    · rfl
  obtain ⟨st',seg,fits,pc⟩ := exec (LeafCode.bStart s) cert.1 st h.fits h.pc
  have keep (x : Reg) (a : x ≠ .x6) (b : x ≠ .x7) (c : x ≠ .x10) (d : x ≠ .x12) (e : x ≠ .x23)
      (f : x ≠ .x8) (g : x ≠ .x24) (i : x ≠ .x19) := bStep_reg o m (2048*t+s) x a b c d e f g i
  have tagC : m.reg .x25 = BitVec.ofNat 64 ((2048*t+s)/65536) :=
    h.keep.tagC.trans (congrArg (BitVec.ofNat 64) (by omega))
  refine ⟨st',?_,⟨fits,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · rw [← nextB,Nat.add_sub_cancel_left]; exact seg
  · rw [pc,nextB]
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.keep.stride
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.keep.step
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.keep.base
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.keep.tiles
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.keep.tagC
  · rw [bStep_x10]
    exact congrArg wordAddress (by unfold ent; omega)
  · rw [bStep_x8,h.regs.table,h.keep.step]
    by_cases c : (2048*t+s)%256 = 255
    · rw [if_pos c]
      exact ofNat_step _ 4096 _ (by omega)
    · rw [if_neg c]
      exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [bStep_x19,h.regs.heap,h.keep.step]
    by_cases c : (2048*t+s)%128 = 127
    · rw [if_pos c]
      exact ofNat_step _ 4096 _ (by omega)
    · rw [if_neg c]
      exact congrArg (BitVec.ofNat 64) (by omega)
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.regs.mode
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.regs.len
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.regs.kind
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.regs.ones
  · rw [bStep_x23,h.tagA]
    exact ofNat_step _ 1 _ (by omega)
  · rw [bStep_x24,h.tagB]
    by_cases c : (2048*t+s)%256 = 255
    · rw [if_pos c]
      exact ofNat_step _ 1 _ (by omega)
    · rw [if_neg c]
      exact congrArg (BitVec.ofNat 64) (by omega)
  · exact h.mem.next (by omega) hj h.tagA h.tagB tagC

theorem phaseB {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : BAt o k msg t 0 st m) (ht : t < 8192) :
    ∀ s ≤ 2048, ∃ st' m', CommitExact.Segment o im (LeafCode.bStart s - LeafCode.bStart 0) st st' ∧
      BAt o k msg t s st' m' := by
  intro s hs
  induction s with
  | zero => exact ⟨st,m,by rw [Nat.sub_self]; exact CommitExact.empty _ _ _,h⟩
  | succ s ih =>
    obtain ⟨st1,m1,seg1,h1⟩ := ih (by omega)
    obtain ⟨st2,seg2,h2⟩ := h1.next ht (by omega)
    refine ⟨st2,_,?_,h2⟩
    have mono : LeafCode.bStart 0 ≤ LeafCode.bStart s ∧ LeafCode.bStart s ≤ LeafCode.bStart (s+1) := by
      unfold LeafCode.bStart; omega
    rw [show LeafCode.bStart (s+1) - LeafCode.bStart 0 =
      (LeafCode.bStart s - LeafCode.bStart 0) + (LeafCode.bStart (s+1) - LeafCode.bStart s) by omega]
    exact CommitExact.compose seg1 seg2

/-! ## The fixed pieces: head, mid, tail and the latch -/

private theorem frame_facts : LeafCode.matchOps LeafCode.headStart LeafCode.headOps = true ∧
    LeafCode.matchOps LeafCode.midStart LeafCode.midOps = true ∧
    LeafCode.matchOps LeafCode.tailStart LeafCode.tailOps = true := by
  have f := LeafCode.frame_verified
  simp only [LeafCode.goodFrame,Bool.and_eq_true] at f
  exact ⟨f.1.1.1.1.1,f.1.1.1.1.2,f.1.1.1.2⟩

private theorem shr8 (n : Nat) (hn : n < 2^64) :
    BitVec.ofNat 64 n >>> (8 : BitVec 6).toNat = BitVec.ofNat 64 (n/256) := by
  have e8 : (8 : BitVec 6).toNat = 8 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [e8,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

theorem tile_head {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : TileAt o k msg t st m) (ht : t < 8192) :
    ∃ st' m', CommitExact.Segment o im 4 st st' ∧ AAt o k msg t 0 st' m' := by
  have z : m.reg .x0 = 0 := (h.fits.registers .x0).symm.trans rfl
  let m1 := m.set .x25 (m.reg .x24 >>> (8 : BitVec 6).toNat)
  let m2 := m1.set .x11 64
  let m3 := m2.set .x13 0
  let m4 := m3.set .x10 (m.reg .x9)
  have e1 : Exec o [.SRLI .x25 .x24 8] m m1 := Exec.ofContract (srli _ _ _ _ _)
  have e2 : Exec o [.ADDI .x11 .x0 64] m1 m2 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    show m.reg .x0 + _ = _
    rw [z] <;> decide))
  have e3 : Exec o [.ADDI .x13 .x0 0] m2 m3 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    show m.reg .x0 + _ = _
    rw [z] <;> decide))
  have e4 : Exec o [.ADDI .x10 .x9 0] m3 m4 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    show m.reg .x9 + _ = _
    rw [show signExtend12 (0 : BitVec 12) = 0 by decide]
    exact BitVec.add_zero _))
  obtain ⟨st',seg,fits,pc⟩ := Exec.combine e1 (Exec.combine e2 (Exec.combine e3 e4)) LeafCode.headStart
    frame_facts.1 st h.fits h.pc
  have keep (x : Reg) (a : x ≠ .x10) (c : x ≠ .x11) (d : x ≠ .x13) (e : x ≠ .x25) : m4.reg x = m.reg x := by
    simp only [m4,m3,m2,m1,Model.set,Ne.symm a,Ne.symm c,Ne.symm d,Ne.symm e,false_and,ite_false]
  refine ⟨st',m4,seg,⟨fits,pc.trans (congrArg addr (by decide)),
    h.regs.frame (fun x a _ c d e => keep x a c d e),?_,?_,?_,rfl,rfl,AMem.start h.pre⟩⟩
  · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.tiles
  · show m.reg .x24 >>> (8 : BitVec 6).toNat = _
    rw [h.regs.tagB,shr8 (2048*t/256) (by omega),show 2048*t/256/256 = 2048*t/65536 by omega]
  · show m.reg .x9 = _
    rw [h.regs.base]
    exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)

theorem tile_mid {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : AAt o k msg t 2048 st m) (ht : t < 8192) :
    ∃ st' m', CommitExact.Segment o im 3 st st' ∧ BAt o k msg t 0 st' m' := by
  have z : m.reg .x0 = 0 := (h.fits.registers .x0).symm.trans rfl
  let m1 := m.set .x11 200
  let m2 := m1.set .x13 1
  let m3 := m2.set .x10 (wordAddress (ent (2048*t+0) - 33))
  have e1 : Exec o [.ADDI .x11 .x0 200] m m1 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    rw [z] <;> decide))
  have e2 : Exec o [.ADDI .x13 .x0 1] m1 m2 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    show m.reg .x0 + _ = _
    rw [z] <;> decide))
  have e3 : Exec o [.ADDI .x10 .x9 3896] m2 m3 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    show m.reg .x9 + _ = _
    rw [h.regs.base,show 4032 + 524288*t = 8*(504 + 65536*t) by omega]
    show wordAddress (504 + 65536*t) + _ = _
    rw [minus (504 + 65536*t) 25 3896 (by omega) rfl]
    exact congrArg wordAddress (by unfold ent; omega)))
  have atMid : st.pc = addr LeafCode.midStart := h.pc
  obtain ⟨st',seg,fits,pc⟩ := Exec.combine e1 (Exec.combine e2 e3) LeafCode.midStart frame_facts.2.1 st
    h.fits atMid
  have keep (x : Reg) (a : x ≠ .x10) (c : x ≠ .x11) (d : x ≠ .x13) : m3.reg x = m.reg x := by
    simp only [m3,m2,m1,Model.set,Ne.symm a,Ne.symm c,Ne.symm d,false_and,ite_false]
  refine ⟨st',m3,seg,⟨fits,pc.trans (congrArg addr (by decide)),⟨?_,?_,?_,?_,?_⟩,⟨rfl,?_,?_,?_,rfl,rfl,?_⟩,
    ?_,?_,h.mem.finish⟩⟩
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.stride
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.step
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.base
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.tiles
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.tagC
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.table
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.heap
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.mode
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.ones
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.tagA
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.regs.tagB

private theorem branch (o : Oracle) (s : MachineState) (pc : s.pc = addr 53526) (v : Word)
    (count : s.getReg .x20 = v) :
    CommitExact.Segment o im 1 s (s.setPC (if v=0 then addr 53528 else addr 53527)) := by
  apply CommitExact.plain o im _ _ (.base (.BEQ .x20 .x0 8)) (fetch_at 53526 _ rfl s pc)
  change some (if s.getReg .x20 == s.getReg .x0 then s.setPC (s.pc+signExtend13 8) else s.setPC (s.pc+4)) = _
  rw [count,show s.getReg .x0=0 from rfl,pc]
  by_cases z : v=0
  · rw [z]; rfl
  · have nz : (v == 0) = false := beq_eq_false_iff_ne.mpr z
    rw [nz,if_neg z]
    rfl

private theorem jump (o : Oracle) (s : MachineState) (pc : s.pc = addr 53527) :
    CommitExact.Segment o im 1 s (s.setPC (addr 8429)) := by
  apply CommitExact.plain o im _ _ (.base (.JAL .x0 1916760)) (fetch_at 53527 _ rfl s pc)
  change some (s.setPC (s.pc+signExtend21 1916760)) = _
  rw [pc]; rfl

/-- The tile latch: `addi x20,x20,-1`, then leave the loop when `x20` reaches 0, else jump back. -/
theorem latch (o : Oracle) (m : Model) (s : MachineState) (pc : s.pc = addr 53525) (fits : Fits s m)
    (n : Nat) (small : n < 8192) (count : m.reg .x20 = BitVec.ofNat 64 (n+1)) :
    ∃ t, CommitExact.Segment o im (if n = 0 then 2 else 3) s t ∧ Fits t (m.set .x20 (BitVec.ofNat 64 n)) ∧
      t.pc = (if n = 0 then addr 53528 else addr 8429) := by
  have dec : Contract o [.ADDI .x20 .x20 4095] m (m.set .x20 (BitVec.ofNat 64 n)) :=
    LeafModel.addi _ _ _ _ _ _ (by
      change m.reg .x20 + 0xffffffffffffffff#64 = _
      rw [count,BitVec.ofNat_add,BitVec.add_assoc]
      exact BitVec.add_zero _)
  obtain ⟨t,trace,ht⟩ := dec s fits
  have seg := trace.segment 53525 pc (by decide +kernel)
  change CommitExact.Segment o im 1 s t at seg
  have here : t.pc = addr 53526 := trace.next_pc _ pc
  let v := BitVec.ofNat 64 n
  have actual : t.getReg .x20 = v := ht.registers _
  have br := branch o t here v actual
  have zero : v = 0 ↔ n = 0 := by
    have lt : n < 2^64 := by omega
    constructor
    · intro h; have w := congrArg BitVec.toNat h
      change n%2^64 = 0 at w; rwa [Nat.mod_eq_of_lt lt] at w
    · intro h; change BitVec.ofNat 64 n = 0; rw [h]; rfl
  by_cases z : n = 0
  · rw [if_pos (zero.mpr z)] at br
    exact ⟨_,by simpa only [z,ite_true] using CommitExact.compose seg br,ht.pc _,by simp [z,MachineState.setPC]⟩
  · rw [if_neg (mt zero.mp z)] at br
    have j := jump o (t.setPC (addr 53527)) rfl
    exact ⟨_,by simpa only [z,ite_false] using CommitExact.compose (CommitExact.compose seg br) j,
      (ht.pc _).pc _,by simp [z,MachineState.setPC]⟩

/-- Head, both phases and the tail word of tile `t`: 45,096 steps from word 8429 to word 53525. -/
theorem tile_body {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : TileAt o k msg t st m) (ht : t < 8192) :
    ∃ st' m', CommitExact.Segment o im 45096 st st' ∧ Fits st' m' ∧ st'.pc = addr 53525 ∧
      TileRegs m' (t+1) ∧ m'.reg .x20 = BitVec.ofNat 64 (8192 - t) ∧ Prefix o k msg (2048*(t+1)) m'.mem := by
  obtain ⟨s1,m1,seg1,h1⟩ := tile_head h ht
  obtain ⟨s2,m2,seg2,h2⟩ := phaseA h1 ht 2048 (Nat.le_refl _)
  obtain ⟨s3,m3,seg3,h3⟩ := tile_mid h2 ht
  obtain ⟨s4,m4,seg4,h4⟩ := phaseB h3 ht 2048 (Nat.le_refl _)
  let m5 := m4.set .x9 (m4.reg .x9 + m4.reg .x21)
  have e5 : Exec o [.ADD .x9 .x9 .x21] m4 m5 := Exec.ofContract (addReg _ _ _ _ _)
  have atTail : s4.pc = addr LeafCode.tailStart := h4.pc
  obtain ⟨s5,seg5,fits5,pc5⟩ := e5 LeafCode.tailStart frame_facts.2.2 s4 h4.fits atTail
  have keep (x : Reg) (a : x ≠ .x9) : m5.reg x = m4.reg x := by
    simp only [m5,Model.set,Ne.symm a,false_and,ite_false]
  have total : 4 + 6*2048 + 3 + (LeafCode.bStart 2048 - LeafCode.bStart 0) + 1 = 45096 := by decide
  refine ⟨s5,m5,?_,fits5,pc5.trans (congrArg addr (by decide)),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [← total]
    exact CommitExact.compose (CommitExact.compose (CommitExact.compose (CommitExact.compose seg1 seg2) seg3)
      seg4) seg5
  · exact (keep _ (by decide)).trans h4.regs.mode
  · exact (keep _ (by decide)).trans h4.regs.ones
  · exact (keep _ (by decide)).trans h4.keep.stride
  · exact (keep _ (by decide)).trans h4.keep.step
  · show m4.reg .x9 + m4.reg .x21 = _
    rw [h4.keep.base,h4.keep.stride]
    exact ofNat_step _ 524288 _ (by omega)
  · exact (keep _ (by decide)).trans (h4.regs.table.trans (congrArg (BitVec.ofNat 64) (by omega)))
  · exact (keep _ (by decide)).trans (h4.regs.heap.trans (congrArg (BitVec.ofNat 64) (by omega)))
  · exact (keep _ (by decide)).trans (h4.tagA.trans (congrArg (BitVec.ofNat 64) (by omega)))
  · exact (keep _ (by decide)).trans (h4.tagB.trans (congrArg (BitVec.ofNat 64) (by omega)))
  · exact (keep _ (by decide)).trans h4.keep.tiles
  · exact h4.mem.finish

theorem tile_step {o : Oracle} {k : SaltTable.Key} {msg : Message} {t : Nat} {st : MachineState} {m : Model}
    (h : TileAt o k msg t st m) (ht : t < 8191) :
    ∃ st' m', CommitExact.Segment o im 45099 st st' ∧ TileAt o k msg (t+1) st' m' := by
  obtain ⟨s5,m5,seg5,fits5,pc5,regs5,tiles5,pre5⟩ := tile_body h (by omega)
  obtain ⟨s6,seg6,fits6,pc6⟩ := latch o m5 s5 pc5 fits5 (8191-t) (by omega)
    (tiles5.trans (congrArg (BitVec.ofNat 64) (by omega)))
  have nz : 8191-t ≠ 0 := by omega
  rw [if_neg nz] at seg6 pc6
  refine ⟨s6,_,CommitExact.compose seg5 seg6,⟨fits6,pc6,regs5.count _,?_,pre5⟩⟩
  show BitVec.ofNat 64 (8191-t) = _
  exact congrArg (BitVec.ofNat 64) (by omega)

/-! ## The first tile and the whole loop -/

def viewOf (s : MachineState) : Model := ⟨s.getReg,memoryView s⟩

theorem viewOf_fits (s : MachineState) : Fits s (viewOf s) := ⟨fun _ => rfl,fun _ _ => rfl⟩
theorem viewOf_mem (s : MachineState) : (viewOf s).mem = memoryView s := rfl
theorem viewOf_reg (s : MachineState) (x : Reg) : (viewOf s).reg x = s.getReg x := rfl

private theorem base0 : (4032 : Word) = BitVec.ofNat 64 (4032 + 524288*0) := by decide +kernel
private theorem table0 : (5637150448 : Word) =
    BitVec.ofNat 64 (8*SaltTable.base+2048+4096*(2048*0/256)) := by decide +kernel
private theorem heap0 : (4831845152 : Word) = BitVec.ofNat 64 (8*heapBase+2048+4096*(2048*0/128)) := by
  decide +kernel
private theorem tagA0 : (0 : Word) = BitVec.ofNat 64 (2048*0) := by decide +kernel
private theorem tagB0 : (0 : Word) = BitVec.ofNat 64 (2048*0/256) := by decide +kernel
private theorem tiles0 : (8192 : Word) = BitVec.ofNat 64 (8192-0) := by decide +kernel

/-- The seed (`seedOps`, words 0..6) writes only `x8`, `x5`, `x10` and `x11`. -/
private theorem seed_x23 (s : MachineState) : (seedState s 7).getReg .x23 = s.getReg .x23 := rfl
private theorem seed_x24 (s : MachineState) : (seedState s 7).getReg .x24 = s.getReg .x24 := rfl

theorem first_tile (o : Oracle) (msg : Message) (r : BitVec (128*LENGTH)) :
    TileAt o (CommitKey.key r) msg 0 (LeafTrace.startState msg r) (viewOf (LeafTrace.startState msg r)) := by
  let s := Artifact.submission.initialState .commit msg
  let d := CommitKey.afterDraw s r
  have here : d.pc = addr 8419 := by
    change (seedState s 7).pc+4 = _
    rw [seed_syscall_pc s rfl]; rfl
  have zA : d.getReg .x23 = 0 :=
    (writeBits_register _ _ _ _).trans ((seed_x23 s).trans (show s.getReg .x23 = 0 from rfl))
  have zB : d.getReg .x24 = 0 :=
    (writeBits_register _ _ _ _).trans ((seed_x24 s).trans (show s.getReg .x24 = 0 from rfl))
  have regs := CommitTile.registers d (CommitKey.base s r) zA zB
  dsimp only at regs
  obtain ⟨mode,table,base,ones,heap,tiles,stride,step,tagA,tagB⟩ := regs
  have same : LeafTrace.startState msg r = CommitTile.before d 10 := rfl
  have pc : (LeafTrace.startState msg r).pc = addr 8429 := by
    rw [same]
    exact (CommitTile.pc_before d here 10 (by decide)).trans rfl
  refine ⟨viewOf_fits _,pc,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try rw [viewOf_reg,same]
  · exact mode
  · exact ones
  · exact stride
  · exact step
  · exact base.trans base0
  · exact table.trans table0
  · exact heap.trans heap0
  · exact tagA.trans tagA0
  · exact tagB.trans tagB0
  · exact tiles.trans tiles0
  · rw [viewOf_mem]
    exact LeafContent.initial o r msg

theorem reach (o : Oracle) (msg : Message) (r : BitVec (128*LENGTH)) (t : Nat) (ht : t < 8192) :
    ∃ s m, CommitExact.Segment o im (45099*t) (LeafTrace.startState msg r) s ∧
      TileAt o (CommitKey.key r) msg t s m := by
  induction t with
  | zero => exact ⟨_,_,CommitExact.empty _ _ _,first_tile o msg r⟩
  | succ t ih =>
    obtain ⟨s,m,run,h⟩ := ih (by omega)
    obtain ⟨s',m',seg,h'⟩ := tile_step h (by omega)
    refine ⟨s',m',?_,h'⟩
    rw [show 45099*(t+1) = 45099*t+45099 by omega]
    exact CommitExact.compose run seg

/-- The last tile: its body, then the latch leaves the loop at word 53528. -/
theorem tile_finish {o : Oracle} {k : SaltTable.Key} {msg : Message} {st : MachineState} {m : Model}
    (h : TileAt o k msg 8191 st m) :
    ∃ st' m', CommitExact.Segment o im 45098 st st' ∧ Fits st' m' ∧ st'.pc = addr 53528 ∧
      st'.getReg .x5 = 0 ∧ st'.getReg .x20 = 0 ∧ Prefix o k msg (2048*(8191+1)) m'.mem := by
  obtain ⟨s5,m5,seg5,fits5,pc5,regs5,tiles5,pre5⟩ := tile_body h (by decide)
  obtain ⟨v,exit,hv,done⟩ := latch o m5 s5 pc5 fits5 0 (by decide) (tiles5.trans rfl)
  rw [if_pos rfl] at exit done
  exact ⟨v,m5.set .x20 (BitVec.ofNat 64 0),CommitExact.compose seg5 exit,hv,done,
    (hv.registers _).trans regs5.mode,(hv.registers _).trans rfl,pre5⟩

theorem total_steps : 45099*8191 + 45098 = 369451007 := by decide
theorem total_leaves : 2048*(8191+1) = LENGTH := by decide +kernel

end CommitGolfCandidate.Reconstruction.YLeafTile
