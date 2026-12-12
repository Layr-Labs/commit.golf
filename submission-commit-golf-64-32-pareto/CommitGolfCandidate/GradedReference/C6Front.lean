import CommitGolfCandidate.GradedReference.C6FrontLib

/-! # C6: the front region of the check image (words 0–4878)

Before its first public call the checker validates the positions, marks the touched leaf groups,
propagates the marks to the cap tree (`M[n] = M[2n] | M[2n+1]`) and lists the frontier nodes. The
front invariant follows every step of that code under the official semantics, for every input:

* setup (`SAt`, words 0–12): the empty opening halts at word 12 with `t0 = 1`, not a public call;
* positions loop (`PAt`, words 13–30): after `i` iterations at most `i` leaf marks are set, each 0
  or 1; the loop runs exactly `K` times or rejects;
* mark propagation (`MAt`, words 31–1050): before block `n` the marks above `n` equal
  `capMarked G` for the set `G` of marked leaves, `|G| ≤ K`;
* frontier scan (`HAt`, `FSAt`, words 1051–4878): `t1 = 512 + 8 · #frontier nodes so far`, at most
  `512 + 8 · 255`.

At word 4879 this establishes the table invariant `AInv K tab[0]`, including `Cap ≤ min(255, 8K)`. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false
set_option maxRecDepth 65536

theorem nope {p q : Prop} (h : ¬ p) : p → q := fun hp => absurd hp h

theorem x0_zero (st : MachineState) : st.getReg .x0 = 0 := rfl

/-! ### Step helpers -/

theorem Writes.r {st nxt : MachineState} {rd : Reg} {v : Word} (W : Writes st nxt rd v) {r : Reg} (h : r ≠ rd) :
    reg nxt r = reg st r := by
  show (nxt.getReg r).toNat = _
  rw [W.other r h]

theorem Writes.d {st nxt : MachineState} {rd : Reg} {v : Word} (W : Writes st nxt rd v) (h : rd ≠ .x0) :
    reg nxt rd = v.toNat := by
  show (nxt.getReg rd).toNat = _
  rw [W.dest h]

theorem Branches.r {st nxt : MachineState} {c : Bool} {off : Word} (B : Branches st nxt c off) (r : Reg) :
    reg nxt r = reg st r := by
  show (nxt.getReg r).toNat = _
  rw [B.regs r]

theorem pcS {st nxt : MachineState} {w w' : Nat} (h : nxt.pc = st.pc + 4) (hpc : st.pc.toNat = 4096 + 4 * w)
    (hw : w < 5830) (e : w + 1 = w') : nxt.pc.toNat = 4096 + 4 * w' := by
  rw [h, pc_next hpc (by omega), e]

theorem br_go {st nxt : MachineState} {c : Bool} {off : Word} (B : Branches st nxt c off) {w o : Nat}
    (hpc : st.pc.toNat = 4096 + 4 * w) (ho : off.toNat = o) (hc : c = true) :
    nxt.pc.toNat = (4096 + 4 * w + o) % 18446744073709551616 := by
  rw [B.taken hc, BitVec.toNat_add, hpc, ho, two_pow_64]

theorem br_stay {st nxt : MachineState} {c : Bool} {off : Word} (B : Branches st nxt c off) {w w' : Nat}
    (hpc : st.pc.toNat = 4096 + 4 * w) (hw : w < 5830) (e : w + 1 = w') (hc : c = false) :
    nxt.pc.toNat = 4096 + 4 * w' := by
  rw [B.fall hc, pc_next hpc (by omega), e]

theorem jal_go {st nxt : MachineState} {off : BitVec 21} (h : ordinaryStep st (.base (.JAL .x0 off)) = some nxt)
    {w o : Nat} (hpc : st.pc.toNat = 4096 + 4 * w) (ho : (signExtend21 off).toNat = o) :
    nxt.pc.toNat = (4096 + 4 * w + o) % 18446744073709551616 ∧ (∀ r, reg nxt r = reg st r) ∧ nxt.mem = st.mem := by
  obtain ⟨regs, mem, pc⟩ := step_JAL0 h
  refine ⟨by rw [pc, BitVec.toNat_add, hpc, ho, two_pow_64], fun r => ?_, mem⟩
  show (nxt.getReg r).toNat = _
  rw [regs]

theorem ult_true {x y : Word} (h : BitVec.ult x y = true) : x.toNat < y.toNat := by
  simpa [BitVec.ult] using h

theorem reg_sb (st : MachineState) (a : Word) (b : BitVec 8) (p : Word) (r : Reg) :
    reg ((st.setByte a b).setPC p) r = reg st r := by
  show (((st.setByte a b).setPC p).getReg r).toNat = _
  rw [MachineState.getReg_setPC, getReg_setByte]

theorem getReg_sb (st : MachineState) (a : Word) (b : BitVec 8) (p : Word) (r : Reg) :
    ((st.setByte a b).setPC p).getReg r = st.getReg r := by
  rw [MachineState.getReg_setPC, getReg_setByte]

theorem reg_sd (st : MachineState) (a v p : Word) (r : Reg) : reg ((st.setMem a v).setPC p) r = reg st r := by
  show (((st.setMem a v).setPC p).getReg r).toNat = _
  rw [MachineState.getReg_setPC, getReg_setMem]

theorem getReg_sd (st : MachineState) (a v p : Word) (r : Reg) :
    ((st.setMem a v).setPC p).getReg r = st.getReg r := by
  rw [MachineState.getReg_setPC, getReg_setMem]

/-! ### Invariant components -/

/-- Registers and memory facts held from the end of setup to word 4879. -/
structure Core (K : Nat) (st : MachineState) : Prop where
  g2 : G2 st
  k1 : 1 ≤ K
  k2 : K ≤ 16777216
  s1 : reg st .x9 = IDX
  s2 : reg st .x18 = K
  s4 : reg st .x20 = 2048

theorem Core.w {K : Nat} {st nxt : MachineState} {rd : Reg} {v : Word} (c : Core K st) (W : Writes st nxt rd v)
    (h9 : Reg.x9 ≠ rd) (h18 : Reg.x18 ≠ rd) (h20 : Reg.x20 ≠ rd) : Core K nxt :=
  ⟨G2_of_mem W.mem c.g2, c.k1, c.k2, (W.r h9).trans c.s1, (W.r h18).trans c.s2, (W.r h20).trans c.s4⟩

theorem Core.b {K : Nat} {st nxt : MachineState} {c' : Bool} {off : Word} (c : Core K st)
    (B : Branches st nxt c' off) : Core K nxt :=
  ⟨G2_of_mem B.mem c.g2, c.k1, c.k2, (B.r _).trans c.s1, (B.r _).trans c.s2, (B.r _).trans c.s4⟩

theorem Core.j {K : Nat} {st nxt : MachineState} (c : Core K st) (regs : ∀ r, reg nxt r = reg st r)
    (g : G2 nxt) : Core K nxt :=
  ⟨g, c.k1, c.k2, (regs _).trans c.s1, (regs _).trans c.s2, (regs _).trans c.s4⟩

/-- Marked leaf groups. -/
def NZ (st : MachineState) : Finset Nat := (Finset.Ico 256 512).filter (fun m => mb st m ≠ 0)

/-- Positions loop: marks below 256 are clear, leaf marks are 0 or 1, at most `i` are set. -/
def LeafOK (st : MachineState) (i : Nat) : Prop :=
  (∀ m, m < 256 → mb st m = 0) ∧ (∀ m, 256 ≤ m → m < 512 → mb st m = 0 ∨ mb st m = 1) ∧ (NZ st).card ≤ i

theorem LeafOK.of_mem {st nxt : MachineState} {i : Nat} (h : nxt.mem = st.mem) (l : LeafOK st i) :
    LeafOK nxt i := by
  have e := mb_of_mem h
  unfold LeafOK NZ at *
  simp only [e]
  exact l

theorem LeafOK.zero {st : MachineState} (zm : ∀ m, m < 512 → mb st m = 0) : LeafOK st 0 := by
  refine ⟨fun m hm => zm m (by omega), fun m _ h2 => Or.inl (zm m h2), ?_⟩
  apply Nat.le_of_eq
  unfold NZ
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  rw [Finset.mem_Ico] at hm
  simp [zm m hm.2]

theorem LeafOK.store {st : MachineState} {i L : Nat} (l : LeafOK st i) (hL : 256 ≤ L) (hL2 : L < 512) (p : Word) :
    LeafOK ((st.setByte (BitVec.ofNat 64 L) 1).setPC p) (i + 1) := by
  obtain ⟨l1, l2, l3⟩ := l
  have e : ∀ m, m < 512 → mb ((st.setByte (BitVec.ofNat 64 L) 1).setPC p) m = if L = m then 1 else mb st m :=
    fun m hm => by rw [mb_setPC, mb_setByte st hL2 hm]
  refine ⟨fun m hm => ?_, fun m h1 h2 => ?_, ?_⟩
  · rw [e m (by omega), ite_eq_right (by omega)]
    exact l1 m hm
  · rw [e m h2]
    split
    · exact Or.inr rfl
    · exact l2 m h1 h2
  · calc (NZ ((st.setByte (BitVec.ofNat 64 L) 1).setPC p)).card ≤ (insert L (NZ st)).card := by
          apply Finset.card_le_card
          intro m hm
          simp only [NZ, Finset.mem_filter, Finset.mem_Ico] at hm
          rw [e m hm.1.2] at hm
          rw [Finset.mem_insert]
          by_cases h : L = m
          · exact Or.inl h.symm
          · right
            rw [ite_eq_right h] at hm
            simp only [NZ, Finset.mem_filter, Finset.mem_Ico]
            exact hm
      _ ≤ (NZ st).card + 1 := Finset.card_insert_le _ _
      _ ≤ i + 1 := by omega

/-- Mark propagation before block `n`: marks above `n` are final, marks `1..n` are clear. -/
def MP (G : Finset Nat) (n : Nat) (st : MachineState) : Prop :=
  ∀ m, 1 ≤ m → m < 512 → mb st m = if n < m then b2 (C5.capMarked G m) else 0

def GOK (K : Nat) (G : Finset Nat) : Prop := (∀ g ∈ G, 256 ≤ g ∧ g < 512) ∧ G.card ≤ K

theorem MP.of_mem {G : Finset Nat} {n : Nat} {st nxt : MachineState} (h : nxt.mem = st.mem) (mp : MP G n st) :
    MP G n nxt := fun m h1 h2 => by rw [mb_of_mem h]; exact mp m h1 h2

theorem MP_of_leaf {st : MachineState} {i : Nat} (l : LeafOK st i) : MP (NZ st) 255 st := by
  intro m h1 h2
  obtain ⟨l1, l2, -⟩ := l
  by_cases hm : 255 < m
  · rw [ite_eq_left hm, cm_leaf _ (by omega)]
    rcases l2 m (by omega) h2 with e | e
    · have : m ∉ NZ st := by simp [NZ, e]
      rw [decide_eq_false this, e]
      rfl
    · have : m ∈ NZ st := by
        simp only [NZ, Finset.mem_filter, Finset.mem_Ico, e]
        exact ⟨⟨by omega, h2⟩, by decide⟩
      rw [decide_eq_true this, e]
      rfl
  · rw [ite_eq_right hm]
    exact l1 m (by omega)

theorem GOK_of_leaf {K i : Nat} {st : MachineState} (l : LeafOK st i) (hi : i ≤ K) : GOK K (NZ st) := by
  refine ⟨fun g hg => ?_, le_trans l.2.2 hi⟩
  simp only [NZ, Finset.mem_filter, Finset.mem_Ico] at hg
  exact hg.1

/-! ### Phase predicates -/

structure SAt (K w : Nat) (st : MachineState) : Prop where
  g2 : G2 st
  zm : ∀ m, m < 512 → mb st m = 0
  kb : K ≤ 16777216
  r13 : reg st .x13 = IDX
  r16 : reg st .x16 = K
  r9 : 2 ≤ w → reg st .x9 = IDX
  r18 : 3 ≤ w → reg st .x18 = K
  r20a : w = 6 → reg st .x20 = 4096
  r20 : 7 ≤ w → reg st .x20 = 2048
  k0 : 8 ≤ w → K = 0
  r5 : 11 ≤ w → reg st .x5 = 1

theorem SAt.alu {K w : Nat} {st nxt : MachineState} {rd : Reg} {v : Word} (h : SAt K w st) (W : Writes st nxt rd v)
    (h13 : Reg.x13 ≠ rd) (h16 : Reg.x16 ≠ rd)
    (r9 : 2 ≤ w + 1 → reg nxt .x9 = IDX) (r18 : 3 ≤ w + 1 → reg nxt .x18 = K)
    (r20a : w + 1 = 6 → reg nxt .x20 = 4096) (r20 : 7 ≤ w + 1 → reg nxt .x20 = 2048)
    (k0 : 8 ≤ w + 1 → K = 0) (r5 : 11 ≤ w + 1 → reg nxt .x5 = 1) : SAt K (w + 1) nxt :=
  ⟨G2_of_mem W.mem h.g2, fun m hm => (mb_of_mem W.mem m).trans (h.zm m hm), h.kb, (W.r h13).trans h.r13,
    (W.r h16).trans h.r16, r9, r18, r20a, r20, k0, r5⟩

theorem SAt.mv {K w w' : Nat} {st nxt : MachineState} (h : SAt K w st) (regs : ∀ r, reg nxt r = reg st r)
    (mem : nxt.mem = st.mem) (hw : 7 ≤ w) (hw6 : w' ≠ 6) (k0 : 8 ≤ w' → K = 0)
    (r5 : 11 ≤ w' → reg st .x5 = 1) : SAt K w' nxt :=
  ⟨G2_of_mem mem h.g2, fun m hm => (mb_of_mem mem m).trans (h.zm m hm), h.kb, (regs _).trans h.r13,
    (regs _).trans h.r16, fun _ => (regs _).trans (h.r9 (by omega)), fun _ => (regs _).trans (h.r18 (by omega)),
    nope hw6, fun _ => (regs _).trans (h.r20 hw), k0, fun hh => (regs _).trans (r5 hh)⟩

structure PAt (K w i : Nat) (st : MachineState) : Prop where
  core : Core K st
  ik : i < K
  leaf : LeafOK st (if 29 ≤ w then i + 1 else i)
  i0 : w ≤ 19 → i = 0
  x6 : 14 ≤ w → reg st .x6 = IDX + 8 * (if w = 30 then i + 1 else i)
  x7a : w = 15 → reg st .x7 = 8 * K
  x7 : 16 ≤ w → reg st .x7 = IDX + 8 * K
  x31 : 17 ≤ w → reg st .x31 = 16777216
  x30 : 18 ≤ w → reg st .x30 = 1
  x28 : w = 26 → reg st .x28 < 16777216
  x29a : w = 27 → reg st .x29 < 256
  x29 : w = 28 → 2048 ≤ reg st .x29 ∧ reg st .x29 < 2304

/-- A step inside the positions loop that changes none of its tracked registers. -/
theorem PAt.mv {K w w' i : Nat} {st nxt : MachineState} (h : PAt K w i st) (core : Core K nxt)
    (mem : nxt.mem = st.mem) (hw : 18 ≤ w) (hwl : w ≤ 28) (hw' : 18 ≤ w') (hwl' : w' ≤ 28)
    (r6 : reg nxt .x6 = reg st .x6) (r7 : reg nxt .x7 = reg st .x7) (r31 : reg nxt .x31 = reg st .x31)
    (r30 : reg nxt .x30 = reg st .x30) (i0 : w' ≤ 19 → i = 0) (x28 : w' = 26 → reg nxt .x28 < 16777216)
    (x29a : w' = 27 → reg nxt .x29 < 256) (x29 : w' = 28 → 2048 ≤ reg nxt .x29 ∧ reg nxt .x29 < 2304) :
    PAt K w' i nxt where
  core := core
  ik := h.ik
  leaf := by
    have l := h.leaf
    rw [ite_eq_right (by omega)] at l ⊢
    exact LeafOK.of_mem mem l
  i0 := i0
  x6 := fun _ => by
    have := h.x6 (by omega)
    rw [ite_eq_right (by omega)] at this ⊢
    rw [r6]
    exact this
  x7a := nope (by omega)
  x7 := fun _ => r7.trans (h.x7 (by omega))
  x31 := fun _ => r31.trans (h.x31 (by omega))
  x30 := fun _ => r30.trans (h.x30 (by omega))
  x28 := x28
  x29a := x29a
  x29 := x29

structure MG (K n j : Nat) (G : Finset Nat) (st : MachineState) : Prop where
  gok : GOK K G
  mp : MP G n st
  x28 : j = 1 ∨ j = 2 → st.getReg .x28 = (b2 (C5.capMarked G (2 * n))).zeroExtend 64
  x29 : j = 2 → st.getReg .x29 = (b2 (C5.capMarked G (2 * n + 1))).zeroExtend 64
  x28c : j = 3 → st.getReg .x28 =
    (b2 (C5.capMarked G (2 * n))).zeroExtend 64 ||| (b2 (C5.capMarked G (2 * n + 1))).zeroExtend 64

def MAt (K n j : Nat) (st : MachineState) : Prop := Core K st ∧ ∃ G, MG K n j G st

def HAt (K j : Nat) (st : MachineState) : Prop :=
  Core K st ∧ ∃ G, GOK K G ∧ MP G 0 st ∧ (j = 1 → reg st .x6 = 512)

structure FSG (K b j : Nat) (G : Finset Nat) (st : MachineState) : Prop where
  gok : GOK K G
  mp : MP G 0 st
  x6 : reg st .x6 = 512 + 8 * cntP G (if j = 7 then b + 1 else b)
  x28 : j = 1 ∨ j = 2 → st.getReg .x28 = (b2 (C5.capMarked G (node b))).zeroExtend 64
  x29 : j = 2 → st.getReg .x29 = (b2 (C5.capMarked G (node b / 2))).zeroExtend 64
  x30 : 3 ≤ j → j ≤ 5 → st.getReg .x30 = if fr G (node b) then 1 else 0
  x31a : j = 4 → reg st .x31 = node b
  x31 : j = 6 → reg st .x31 = if fr G (node b) then 8 else 0

def FSAt (K b j : Nat) (st : MachineState) : Prop := Core K st ∧ ∃ G, FSG K b j G st

/-- **The front invariant**: the pc is at one of words 0–4878 and that word's facts hold. -/
def FInv (K : Nat) (st : MachineState) : Prop :=
  (∃ w, w ≤ 12 ∧ st.pc.toNat = 4096 + 4 * w ∧ SAt K w st) ∨
  (∃ w i, 13 ≤ w ∧ w ≤ 30 ∧ st.pc.toNat = 4096 + 4 * w ∧ PAt K w i st) ∨
  (∃ n j, 1 ≤ n ∧ n ≤ 255 ∧ j < 4 ∧ st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n) + j) ∧ MAt K n j st) ∨
  (∃ j, j < 2 ∧ st.pc.toNat = 4096 + 4 * (1051 + j) ∧ HAt K j st) ∨
  (∃ b j, b < 510 ∧ j < (fsBlock (node b)).length ∧ st.pc.toNat = 4096 + 4 * (1053 + fsOff b + j) ∧ FSAt K b j st)

/-- Where one front step can go: the front again, or a table entry with potential at most
`90K + min(255, 8K)`. -/
def FNext (K : Nat) (nxt : MachineState) : Prop :=
  FInv K nxt ∨ ∃ k e, Data.tab[k]? = some e ∧ nxt.pc.toNat = 4096 + 4 * (base + k) ∧ AInv K e nxt ∧
    pot K e.region e.w nxt ≤ 90 * K + min 255 (8 * K)

theorem toS {K : Nat} {nxt : MachineState} (w : Nat) (hw : w ≤ 12) (hpc : nxt.pc.toNat = 4096 + 4 * w)
    (h : SAt K w nxt) : FNext K nxt := Or.inl (Or.inl ⟨w, hw, hpc, h⟩)

theorem toP {K : Nat} {nxt : MachineState} (w i : Nat) (h1 : 13 ≤ w) (h2 : w ≤ 30)
    (hpc : nxt.pc.toNat = 4096 + 4 * w) (h : PAt K w i nxt) : FNext K nxt :=
  Or.inl (Or.inr (Or.inl ⟨w, i, h1, h2, hpc, h⟩))

theorem toM {K : Nat} {nxt : MachineState} (n j : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 255) (hj : j < 4)
    (hpc : nxt.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n) + j)) (h : MAt K n j nxt) : FNext K nxt :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨n, j, h1, h2, hj, hpc, h⟩)))

theorem toH {K : Nat} {nxt : MachineState} (j : Nat) (hj : j < 2) (hpc : nxt.pc.toNat = 4096 + 4 * (1051 + j))
    (h : HAt K j nxt) : FNext K nxt := Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, hpc, h⟩))))

theorem toFS {K : Nat} {nxt : MachineState} (b j : Nat) (hb : b < 510) (hj : j < (fsBlock (node b)).length)
    (hpc : nxt.pc.toNat = 4096 + 4 * (1053 + fsOff b + j)) (h : FSAt K b j nxt) : FNext K nxt :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, j, hb, hj, hpc, h⟩))))

theorem tab_948 : Data.tab[948]? = some ⟨[], 0, 0⟩ := rfl

theorem holds_nil (st : MachineState) : Holds [] st := fun _ => Itv.mem_top _

/-- Jumps to the reject path (word 5827) enter a region-0 table entry. -/
theorem toReject (K : Nat) {nxt : MachineState} (hpc : nxt.pc.toNat = 4096 + 4 * 5827) (g : G2 nxt) :
    FNext K nxt :=
  Or.inr ⟨948, ⟨[], 0, 0⟩, tab_948, hpc, ⟨holds_nil nxt, g, fun h => absurd rfl h⟩, by simp [pot]⟩

theorem lui1 : (((1#20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64).toNat = 4096 := by decide

theorem lui4096 : (((4096#20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64).toNat = 16777216 := by decide

theorem sx2048 : (signExtend12 2048#12).toNat = 18446744073709549568 := by decide

theorem sx2304 : (signExtend12 2304#12).toNat = 18446744073709549824 := by decide

theorem sx2560 : (signExtend12 (BitVec.ofNat 12 2560)).toNat = 18446744073709550080 := by decide

/-! ### Setup (words 0–12) -/

theorem S_step (K : Nat) {w : Nat} {st nxt : MachineState} (hw : w ≤ 12) (hpc : st.pc.toNat = 4096 + 4 * w)
    (h : SAt K w st) (hstep : ordinaryStep st (.base (prog.getD w .ECALL)) = some nxt) : FNext K nxt := by
  interval_cases w
  · rw [front_at (w := 0) (i := .ADDI .x8 .x11 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 1 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (nope (by decide)) (nope (by decide)) (nope (by decide))
        (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 1) (i := .ADDI .x9 .x13 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 2 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide)
        (fun _ => (W.d (by decide)).trans (by rw [sx0, BitVec.add_zero]; exact h.r13))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 2) (i := .ADDI .x18 .x16 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 3 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.d (by decide)).trans (by rw [sx0, BitVec.add_zero]; exact h.r16))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 3) (i := .ADDI .x19 .x15 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 4 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num)))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 4) (i := .ADDI .x25 .x14 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 5 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num)))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 5) (i := .LUI .x20 1#20) (by norm_num) rfl] at hstep
    have W := step_LUI hstep
    exact toS 6 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num)))
        (fun _ => (W.d (by decide)).trans lui1) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 6) (i := .ADDI .x20 .x20 2048#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    have e20 : (st.getReg .x20).toNat = 4096 := h.r20a rfl
    exact toS 7 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num))) (nope (by decide))
        (fun _ => (W.d (by decide)).trans (by rw [BitVec.toNat_add, e20, sx2048]))
        (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 7) (i := .BNE .x18 .x0 24#13) (by norm_num) rfl] at hstep
    have B := step_BNE hstep
    cases hc : (st.getReg .x18 != st.getReg .x0)
    · have e := bne_false hc
      rw [x0_zero] at e
      have k0 : K = 0 := by have := h.r18 (by norm_num); simp only [reg] at this; rw [← this, e]; rfl
      exact toS 8 (by norm_num) (br_stay B hpc (by norm_num) rfl hc)
        (h.mv B.r B.mem (by norm_num) (by decide) (fun _ => k0) (nope (by decide)))
    · have e := bne_true hc
      rw [x0_zero] at e
      have k1 : 1 ≤ K := by
        have := h.r18 (by norm_num); simp only [reg] at this; rw [this] at e
        have : K ≠ 0 := e; omega
      have zm' : ∀ m, m < 512 → mb nxt m = 0 := fun m hm => (mb_of_mem B.mem m).trans (h.zm m hm)
      refine toP 13 0 (by norm_num) (by norm_num) ((br_go B hpc (o := 24) (by decide) hc).trans (by norm_num)) ?_
      exact {
        core := ⟨G2_of_mem B.mem h.g2, k1, h.kb, (B.r _).trans (h.r9 (by norm_num)),
          (B.r _).trans (h.r18 (by norm_num)), (B.r _).trans (h.r20 (by norm_num))⟩
        ik := k1
        leaf := LeafOK.zero zm'
        i0 := fun _ => rfl
        x6 := nope (by decide)
        x7a := nope (by decide)
        x7 := nope (by decide)
        x31 := nope (by decide)
        x30 := nope (by decide)
        x28 := nope (by decide)
        x29a := nope (by decide)
        x29 := nope (by decide) }
  · rw [front_at (w := 8) (i := .BEQ .x17 .x0 8#13) (by norm_num) rfl] at hstep
    have B := step_BEQ hstep
    have k0 := h.k0 (by norm_num)
    cases hc : (st.getReg .x17 == st.getReg .x0)
    · exact toS 9 (by norm_num) (br_stay B hpc (by norm_num) rfl hc)
        (h.mv B.r B.mem (by norm_num) (by decide) (fun _ => k0) (nope (by decide)))
    · exact toS 10 (by norm_num) ((br_go B hpc (o := 8) (by decide) hc).trans (by norm_num))
        (h.mv B.r B.mem (by norm_num) (by decide) (fun _ => k0) (nope (by decide)))
  · rw [front_at (w := 9) (i := .JAL .x0 23272#21) (by norm_num) rfl] at hstep
    obtain ⟨hq, -, mem⟩ := jal_go hstep hpc (o := 23272) (by decide)
    exact toReject K (hq.trans (by norm_num)) (G2_of_mem mem h.g2)
  · rw [front_at (w := 10) (i := .ADDI .x5 .x0 1#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 11 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num))) (nope (by decide))
        (fun _ => (W.r (by decide)).trans (h.r20 (by norm_num))) (fun _ => h.k0 (by norm_num))
        (fun _ => (W.d (by decide)).trans (by rw [x0_zero]; decide)))
  · rw [front_at (w := 11) (i := .ADDI .x10 .x0 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toS 12 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.alu W (by decide) (by decide) (fun _ => (W.r (by decide)).trans (h.r9 (by norm_num)))
        (fun _ => (W.r (by decide)).trans (h.r18 (by norm_num))) (nope (by decide))
        (fun _ => (W.r (by decide)).trans (h.r20 (by norm_num))) (fun _ => h.k0 (by norm_num))
        (fun _ => (W.r (by decide)).trans (h.r5 (by norm_num))))
  · rw [front_at (w := 12) (i := .ECALL) (by norm_num) rfl,
      show ordinaryStep st (.base .ECALL) = none from rfl] at hstep
    cases hstep

/-! ### Positions loop (words 13–30) -/

theorem P_step (K : Nat) {w i : Nat} {st nxt : MachineState} (h1 : 13 ≤ w) (h2 : w ≤ 30)
    (hpc : st.pc.toNat = 4096 + 4 * w) (h : PAt K w i st)
    (hstep : ordinaryStep st (.base (prog.getD w .ECALL)) = some nxt) : FNext K nxt := by
  have c := h.core
  interval_cases w
  · rw [front_at (w := 13) (i := .ADDI .x6 .x9 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    obtain rfl := h.i0 (by norm_num)
    refine toP 14 0 (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := fun _ => rfl
      x6 := fun _ => by
        show reg nxt .x6 = IDX + 8 * 0
        rw [Nat.mul_zero, Nat.add_zero]
        exact (W.d (by decide)).trans (by rw [sx0, BitVec.add_zero]; exact c.s1)
      x7a := nope (by decide)
      x7 := nope (by decide)
      x31 := nope (by decide)
      x30 := nope (by decide)
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 14) (i := .SLLI .x7 .x18 3#6) (by norm_num) rfl] at hstep
    have W := step_SLLI hstep
    refine toP 15 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := fun _ => h.i0 (by norm_num)
      x6 := fun _ => (W.r (by decide)).trans (h.x6 (by norm_num))
      x7a := fun _ => (W.d (by decide)).trans (by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        change (st.getReg .x18).toNat * 2 ^ 3 % 2 ^ 64 = _
        have : (st.getReg .x18).toNat = K := c.s2
        rw [this, two_pow_64]
        have := c.k2
        omega)
      x7 := nope (by decide)
      x31 := nope (by decide)
      x30 := nope (by decide)
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 15) (i := .ADD .x7 .x7 .x9) (by norm_num) rfl] at hstep
    have W := step_ADD hstep
    refine toP 16 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := fun _ => h.i0 (by norm_num)
      x6 := fun _ => (W.r (by decide)).trans (h.x6 (by norm_num))
      x7a := nope (by decide)
      x7 := fun _ => (W.d (by decide)).trans (by
        rw [BitVec.toNat_add, two_pow_64]
        have a : (st.getReg .x7).toNat = 8 * K := h.x7a rfl
        have b : (st.getReg .x9).toNat = IDX := c.s1
        rw [a, b]
        have := c.k2
        unfold IDX
        omega)
      x31 := nope (by decide)
      x30 := nope (by decide)
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 16) (i := .LUI .x31 4096#20) (by norm_num) rfl] at hstep
    have W := step_LUI hstep
    refine toP 17 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := fun _ => h.i0 (by norm_num)
      x6 := fun _ => (W.r (by decide)).trans (h.x6 (by norm_num))
      x7a := nope (by decide)
      x7 := fun _ => (W.r (by decide)).trans (h.x7 (by norm_num))
      x31 := fun _ => (W.d (by decide)).trans lui4096
      x30 := nope (by decide)
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 17) (i := .ADDI .x30 .x0 1#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    refine toP 18 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := fun _ => h.i0 (by norm_num)
      x6 := fun _ => (W.r (by decide)).trans (h.x6 (by norm_num))
      x7a := nope (by decide)
      x7 := fun _ => (W.r (by decide)).trans (h.x7 (by norm_num))
      x31 := fun _ => (W.r (by decide)).trans (h.x31 (by norm_num))
      x30 := fun _ => (W.d (by decide)).trans (by rw [x0_zero]; decide)
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 18) (i := .LD .x28 .x6 0#12) (by norm_num) rfl] at hstep
    have W := step_LD hstep
    exact toP 19 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.mv (c.w W (by decide) (by decide) (by decide)) W.mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (W.r (by decide)) (W.r (by decide)) (W.r (by decide)) (W.r (by decide))
        (fun _ => h.i0 (by norm_num)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 19) (i := .JAL .x0 20#21) (by norm_num) rfl] at hstep
    obtain ⟨hq, regs, mem⟩ := jal_go hstep hpc (o := 20) (by decide)
    exact toP 24 i (by norm_num) (by norm_num) (hq.trans (by norm_num))
      (h.mv (c.j regs (G2_of_mem mem c.g2)) mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (regs _) (regs _) (regs _) (regs _) (nope (by decide)) (nope (by decide)) (nope (by decide))
        (nope (by decide)))
  · rw [front_at (w := 20) (i := .LD .x29 .x6 0#12) (by norm_num) rfl] at hstep
    have W := step_LD hstep
    exact toP 21 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.mv (c.w W (by decide) (by decide) (by decide)) W.mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (W.r (by decide)) (W.r (by decide)) (W.r (by decide)) (W.r (by decide))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 21) (i := .BLTU .x28 .x29 8#13) (by norm_num) rfl] at hstep
    have B := step_BLTU hstep
    cases hc : BitVec.ult (st.getReg .x28) (st.getReg .x29)
    · exact toP 22 i (by norm_num) (by norm_num) (br_stay B hpc (by norm_num) rfl hc)
        (h.mv (c.b B) B.mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B.r _) (B.r _) (B.r _)
          (B.r _) (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
    · exact toP 23 i (by norm_num) (by norm_num) ((br_go B hpc (o := 8) (by decide) hc).trans (by norm_num))
        (h.mv (c.b B) B.mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B.r _) (B.r _) (B.r _)
          (B.r _) (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 22) (i := .JAL .x0 23220#21) (by norm_num) rfl] at hstep
    obtain ⟨hq, -, mem⟩ := jal_go hstep hpc (o := 23220) (by decide)
    exact toReject K (hq.trans (by norm_num)) (G2_of_mem mem c.g2)
  · rw [front_at (w := 23) (i := .ADDI .x28 .x29 0#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    exact toP 24 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.mv (c.w W (by decide) (by decide) (by decide)) W.mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (W.r (by decide)) (W.r (by decide)) (W.r (by decide)) (W.r (by decide))
        (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 24) (i := .BLTU .x28 .x31 8#13) (by norm_num) rfl] at hstep
    have B := step_BLTU hstep
    cases hc : BitVec.ult (st.getReg .x28) (st.getReg .x31)
    · exact toP 25 i (by norm_num) (by norm_num) (br_stay B hpc (by norm_num) rfl hc)
        (h.mv (c.b B) B.mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B.r _) (B.r _) (B.r _)
          (B.r _) (nope (by decide)) (nope (by decide)) (nope (by decide)) (nope (by decide)))
    · have lt := ult_true hc
      have e31 : (st.getReg .x31).toNat = 16777216 := h.x31 (by norm_num)
      exact toP 26 i (by norm_num) (by norm_num) ((br_go B hpc (o := 8) (by decide) hc).trans (by norm_num))
        (h.mv (c.b B) B.mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B.r _) (B.r _) (B.r _)
          (B.r _) (nope (by decide)) (fun _ => by rw [B.r]; show (st.getReg .x28).toNat < _; omega)
          (nope (by decide)) (nope (by decide)))
  · rw [front_at (w := 25) (i := .JAL .x0 23208#21) (by norm_num) rfl] at hstep
    obtain ⟨hq, -, mem⟩ := jal_go hstep hpc (o := 23208) (by decide)
    exact toReject K (hq.trans (by norm_num)) (G2_of_mem mem c.g2)
  · rw [front_at (w := 26) (i := .SRLI .x29 .x28 16#6) (by norm_num) rfl] at hstep
    have W := step_SRLI hstep
    have lt : (st.getReg .x28).toNat < 16777216 := h.x28 rfl
    exact toP 27 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.mv (c.w W (by decide) (by decide) (by decide)) W.mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (W.r (by decide)) (W.r (by decide)) (W.r (by decide)) (W.r (by decide))
        (nope (by decide)) (nope (by decide))
        (fun _ => by
          rw [W.d (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          change (st.getReg .x28).toNat / 2 ^ 16 < 256
          omega)
        (nope (by decide)))
  · rw [front_at (w := 27) (i := .ADD .x29 .x29 .x20) (by norm_num) rfl] at hstep
    have W := step_ADD hstep
    have lt : (st.getReg .x29).toNat < 256 := h.x29a rfl
    have e20 : (st.getReg .x20).toNat = 2048 := c.s4
    exact toP 28 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      (h.mv (c.w W (by decide) (by decide) (by decide)) W.mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (W.r (by decide)) (W.r (by decide)) (W.r (by decide)) (W.r (by decide))
        (nope (by decide)) (nope (by decide)) (nope (by decide))
        (fun _ => by
          rw [W.d (by decide), BitVec.toNat_add, e20, two_pow_64]
          omega))
  · rw [front_at (w := 28) (i := .SB .x29 .x30 2304#12) (by norm_num) rfl] at hstep
    have e := step_SB hstep
    obtain ⟨lo, hi⟩ := h.x29 rfl
    have lo' : 2048 ≤ (st.getReg .x29).toNat := lo
    have hi' : (st.getReg .x29).toNat < 2304 := hi
    have e30 : (st.getReg .x30).toNat = 1 := h.x30 (by norm_num)
    have addr : st.getReg .x29 + signExtend12 2304#12 = BitVec.ofNat 64 (reg st .x29 - 1792) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sx2304, BitVec.toNat_ofNat, two_pow_64]
      change ((st.getReg .x29).toNat + _) % _ = ((st.getReg .x29).toNat - 1792) % _
      omega
    have val : (st.getReg .x30).truncate 8 = (1 : BitVec 8) := by
      rw [show st.getReg .x30 = 1#64 from BitVec.eq_of_toNat_eq (e30.trans rfl)]
      rfl
    rw [addr, val] at e
    subst e
    have l : LeafOK st i := by
      have := h.leaf
      rw [ite_eq_right (by norm_num)] at this
      exact this
    have regs := reg_sb st (BitVec.ofNat 64 (reg st .x29 - 1792)) 1 (st.pc + 4)
    refine toP 29 i (by norm_num) (by norm_num) (pc_next hpc (by norm_num)) ?_
    exact {
      core := c.j regs (G2_setByte (by rw [BitVec.toNat_ofNat, two_pow_64]; omega) c.g2)
      ik := h.ik
      leaf := by
        rw [ite_eq_left (by norm_num)]
        exact l.store (by omega) (by omega) _
      i0 := nope (by decide)
      x6 := fun _ => (regs _).trans (h.x6 (by norm_num))
      x7a := nope (by decide)
      x7 := fun _ => (regs _).trans (h.x7 (by norm_num))
      x31 := fun _ => (regs _).trans (h.x31 (by norm_num))
      x30 := fun _ => (regs _).trans (h.x30 (by norm_num))
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 29) (i := .ADDI .x6 .x6 8#12) (by norm_num) rfl] at hstep
    have W := step_ADDI hstep
    have e6 : (st.getReg .x6).toNat = IDX + 8 * i := by
      have := h.x6 (by norm_num)
      rw [ite_eq_right (by norm_num)] at this
      exact this
    have ik := h.ik
    have k2 := c.k2
    refine toP 30 i (by norm_num) (by norm_num) (pcS W.pc hpc (by norm_num) rfl) ?_
    exact {
      core := c.w W (by decide) (by decide) (by decide)
      ik := h.ik
      leaf := LeafOK.of_mem W.mem h.leaf
      i0 := nope (by decide)
      x6 := fun _ => (W.d (by decide)).trans (by
        rw [ite_eq_left rfl, BitVec.toNat_add, sx8, e6, two_pow_64]
        unfold IDX
        simp only [BitVec.toNat_ofNat]
        omega)
      x7a := nope (by decide)
      x7 := fun _ => (W.r (by decide)).trans (h.x7 (by norm_num))
      x31 := fun _ => (W.r (by decide)).trans (h.x31 (by norm_num))
      x30 := fun _ => (W.r (by decide)).trans (h.x30 (by norm_num))
      x28 := nope (by decide)
      x29a := nope (by decide)
      x29 := nope (by decide) }
  · rw [front_at (w := 30) (i := .BNE .x6 .x7 8152#13) (by norm_num) rfl] at hstep
    have B := step_BNE hstep
    have e6 : (st.getReg .x6).toNat = IDX + 8 * (i + 1) := by
      have := h.x6 (by norm_num)
      rw [ite_eq_left rfl] at this
      exact this
    have e7 : (st.getReg .x7).toNat = IDX + 8 * K := h.x7 (by norm_num)
    have l : LeafOK st (i + 1) := by
      have := h.leaf
      rw [ite_eq_left (by norm_num)] at this
      exact this
    have ik := h.ik
    cases hc : (st.getReg .x6 != st.getReg .x7)
    · -- loop exit: i + 1 = K
      have eq := bne_false hc
      rw [e6, e7] at eq
      have hK : i + 1 = K := by omega
      have l' : LeafOK nxt (i + 1) := LeafOK.of_mem B.mem l
      refine toM 255 0 (by norm_num) (by norm_num) (by norm_num) (br_stay B hpc (by norm_num) rfl hc) ?_
      exact ⟨c.b B, NZ nxt, ⟨GOK_of_leaf l' (by omega), MP_of_leaf l', nope (by decide), nope (by decide),
        nope (by decide)⟩⟩
    · have ne := bne_true hc
      rw [e6, e7] at ne
      have hK : i + 1 < K := by omega
      refine toP 20 (i + 1) (by norm_num) (by norm_num) ((br_go B hpc (o := 18446744073709551576) (by decide) hc).trans (by norm_num)) ?_
      exact {
        core := c.b B
        ik := hK
        leaf := LeafOK.of_mem B.mem l
        i0 := nope (by decide)
        x6 := fun _ => (B.r _).trans e6
        x7a := nope (by decide)
        x7 := fun _ => (B.r _).trans e7
        x31 := fun _ => (B.r _).trans (h.x31 (by norm_num))
        x30 := fun _ => (B.r _).trans (h.x30 (by norm_num))
        x28 := nope (by decide)
        x29a := nope (by decide)
        x29 := nope (by decide) }

/-! ### Mark propagation (words 31–1050) -/

theorem M_step (K : Nat) {n j : Nat} {st nxt : MachineState} (h1 : 1 ≤ n) (h2 : n ≤ 255) (hj : j < 4)
    (hpc : st.pc.toNat = 4096 + 4 * (31 + 4 * (255 - n) + j)) (h : MAt K n j st)
    (hstep : ordinaryStep st (.base (prog.getD (31 + 4 * (255 - n) + j) .ECALL)) = some nxt) : FNext K nxt := by
  obtain ⟨c, G, g⟩ := h
  rw [prog_mp h1 h2 hj] at hstep
  interval_cases j
  · rw [show (mpBlock n).getD 0 .ECALL = .LBU .x28 .x20 (BitVec.ofNat 12 (2048 + 2 * n)) from rfl] at hstep
    have W := step_LBU hstep
    have v : nxt.getReg .x28 = (b2 (C5.capMarked G (2 * n))).zeroExtend 64 := by
      rw [W.dest (by decide), mark_addr c.s4 (by omega), mb_eq, g.mp (2 * n) (by omega) (by omega),
        ite_eq_left (by omega)]
    exact toM n 1 h1 h2 (by norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, fun _ => v,
        nope (by decide), nope (by decide)⟩
  · rw [show (mpBlock n).getD 1 .ECALL = .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + 2 * n + 1)) from rfl] at hstep
    have W := step_LBU hstep
    have a := mark_addr c.s4 (x := 2 * n + 1) (by omega)
    rw [← Nat.add_assoc] at a
    have v : nxt.getReg .x29 = (b2 (C5.capMarked G (2 * n + 1))).zeroExtend 64 := by
      rw [W.dest (by decide), a, mb_eq, g.mp (2 * n + 1) (by omega) (by omega), ite_eq_left (by omega)]
    exact toM n 2 h1 h2 (by norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp,
        fun _ => (W.other _ (by decide)).trans (g.x28 (Or.inl rfl)), fun _ => v, nope (by decide)⟩
  · rw [show (mpBlock n).getD 2 .ECALL = .OR .x28 .x28 .x29 from rfl] at hstep
    have W := step_OR hstep
    exact toM n 3 h1 h2 (by norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, nope (by decide),
        nope (by decide), fun _ => by rw [W.dest (by decide), g.x28 (Or.inr rfl), g.x29 rfl]⟩
  · rw [show (mpBlock n).getD 3 .ECALL = .SB .x20 .x28 (BitVec.ofNat 12 (2048 + n)) from rfl] at hstep
    have e := step_SB hstep
    rw [mark_addr c.s4 (x := n) (by omega), g.x28c rfl, or_b2, ← cm_int G h1 (by omega)] at e
    subst e
    have regs := reg_sb st (BitVec.ofNat 64 n) (b2 (C5.capMarked G n)) (st.pc + 4)
    have g2 := G2_of_mem (mem_setPC _ (st.pc + 4))
      (G2_setByte (x := BitVec.ofNat 64 n) (b := b2 (C5.capMarked G n))
        (by rw [BitVec.toNat_ofNat, two_pow_64]; omega) c.g2)
    have mp' : MP G (n - 1) ((st.setByte (BitVec.ofNat 64 n) (b2 (C5.capMarked G n))).setPC (st.pc + 4)) := by
      intro m hm1 hm2
      rw [mb_setPC, mb_setByte st (by omega) hm2]
      by_cases hnm : n = m
      · subst hnm
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right hnm, g.mp m hm1 hm2]
        by_cases hlt : n < m
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    have hq := pc_next hpc (by omega)
    rcases Nat.lt_or_ge 1 n with hn | hn
    · exact toM (n - 1) 0 (by omega) (by omega) (by norm_num) (hq.trans (by omega))
        ⟨c.j regs g2, G, g.gok, mp', nope (by decide), nope (by decide), nope (by decide)⟩
    · obtain rfl : n = 1 := by omega
      exact toH 0 (by norm_num) (hq.trans (by norm_num))
        ⟨c.j regs g2, G, g.gok, (show MP G 0 _ from mp'), nope (by decide)⟩

/-! ### Frontier scan (words 1051–4878) and the hand-off at word 4879 -/

theorem fsBlock_7 {n : Nat} (h : 256 ≤ n) : (fsBlock n).getD 7 .ECALL = .ADD .x7 .x7 .x30 := by
  unfold fsBlock
  rw [ite_eq_left h]
  rfl

theorem tab_0 : Data.tab[0]? = some ⟨[(6, ⟨512, 2552⟩), (9, ⟨8187289632, 8187289632⟩), (18, ⟨1, 16777216⟩),
    (20, ⟨2048, 2048⟩)], 1, 0⟩ := rfl

/-- With the marks final, the nonzero mark bytes `1 … 255` are exactly the cap-loop calls. -/
theorem Cap_of_MP {G : Finset Nat} {st : MachineState} (mp : MP G 0 st) : Cap st = (C5.capCalls G).card := by
  unfold Cap capCnt C5.capCalls
  congr 1
  apply Finset.filter_congr
  intro m hm
  rw [Finset.mem_Icc] at hm
  rw [mp m hm.1 (by omega), ite_eq_left (by omega)]
  exact b2_ne_zero _

/-- **Hand-off to the table region**: at word 4879 the table invariant of entry 0 holds, with
`Cap ≤ min(255, 8K)` and potential `90K + Cap ≤ 90K + min(255, 8K)`. -/
theorem handoff (K : Nat) {nxt : MachineState} (hpc : nxt.pc.toNat = 4096 + 4 * (base + 0)) (c : Core K nxt)
    (G : Finset Nat) (gok : GOK K G) (mp : MP G 0 nxt) (x6 : reg nxt .x6 = 512 + 8 * cntP G 510) :
    FNext K nxt := by
  have cl := cntP_le G 510
  have gk := gok.2
  have cap2 : Cap nxt ≤ min 255 (8 * K) := by
    rw [Cap_of_MP mp]
    exact le_trans (C5.capCalls_card_le G fun g hg => (gok.1 g hg).2) (min_le_min_left _ (by omega))
  have cap : Cap nxt ≤ 8 * K := le_trans cap2 (min_le_right _ _)
  have hH : Holds [(6, ⟨512, 2552⟩), (9, ⟨8187289632, 8187289632⟩), (18, ⟨1, 16777216⟩), (20, ⟨2048, 2048⟩)] nxt := by
    have := holds_override (holds_nil nxt) [(6, ⟨512, 2552⟩), (9, ⟨8187289632, 8187289632⟩),
      (18, ⟨1, 16777216⟩), (20, ⟨2048, 2048⟩)] ?_
    · rwa [List.append_nil] at this
    · intro p hp r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · obtain rfl : r = .x6 := reg_toNat_inj hr
        show 512 ≤ reg nxt .x6 ∧ reg nxt .x6 ≤ 2552
        omega
      · obtain rfl : r = .x9 := reg_toNat_inj hr
        show 8187289632 ≤ reg nxt .x9 ∧ reg nxt .x9 ≤ 8187289632
        have := c.s1
        unfold IDX at this
        omega
      · obtain rfl : r = .x18 := reg_toNat_inj hr
        show 1 ≤ reg nxt .x18 ∧ reg nxt .x18 ≤ 16777216
        have := c.s2
        have := c.k1
        have := c.k2
        omega
      · obtain rfl : r = .x20 := reg_toNat_inj hr
        show 2048 ≤ reg nxt .x20 ∧ reg nxt .x20 ≤ 2048
        have := c.s4
        omega
  refine Or.inr ⟨0, _, tab_0, hpc, ⟨hH, c.g2, fun _ => ⟨cap, c.k1, ?_⟩⟩, ?_⟩
  · show reg nxt .x18 = K ∧ reg nxt .x6 % 8 = 0
    exact ⟨c.s2, by rw [x6]; omega⟩
  · show 90 * K + Cap nxt ≤ 90 * K + min 255 (8 * K)
    omega

/-- The end of frontier block `b`: on to block `b + 1`, or after block 509 to word 4879. -/
theorem fs_next (K : Nat) {b j : Nat} {nxt : MachineState} (hb : b < 510) (hj : j + 1 = (fsBlock (node b)).length)
    (hpc : nxt.pc.toNat = 4096 + 4 * (1053 + fsOff b + j + 1)) (c : Core K nxt) (G : Finset Nat) (gok : GOK K G)
    (mp : MP G 0 nxt) (x6 : reg nxt .x6 = 512 + 8 * cntP G (b + 1)) : FNext K nxt := by
  have e := fsOff_succ hb
  rcases Nat.lt_or_ge (b + 1) 510 with hb' | hb'
  · refine toFS (b + 1) 0 hb' (by rw [fsBlock_length]; split <;> norm_num) (hpc.trans (by omega))
      ⟨c, G, gok, mp, ?_, nope (by decide), nope (by decide), nope (by decide), nope (by decide), nope (by decide)⟩
    rw [ite_eq_right (by decide)]
    exact x6
  · have hb1 : b + 1 = 510 := by omega
    rw [hb1, fsOff_510] at e
    rw [hb1] at x6
    exact handoff K (hpc.trans (by rw [show base = 4879 from rfl]; omega)) c G gok mp x6

theorem H_step (K : Nat) {j : Nat} {st nxt : MachineState} (hj : j < 2) (hpc : st.pc.toNat = 4096 + 4 * (1051 + j))
    (h : HAt K j st) (hstep : ordinaryStep st (.base (prog.getD (1051 + j) .ECALL)) = some nxt) : FNext K nxt := by
  obtain ⟨c, G, gok, mp, hx6⟩ := h
  rw [prog_head hj] at hstep
  interval_cases j
  · rw [show fsHead.getD 0 .ECALL = .ADDI .x6 .x20 (BitVec.ofNat 12 2560) from rfl] at hstep
    have W := step_ADDI hstep
    have e20 : (st.getReg .x20).toNat = 2048 := c.s4
    exact toH 1 (by norm_num) (pcS W.pc hpc (by norm_num) rfl)
      ⟨c.w W (by decide) (by decide) (by decide), G, gok, MP.of_mem W.mem mp,
        fun _ => (W.d (by decide)).trans (by rw [BitVec.toNat_add, e20, sx2560])⟩
  · rw [show fsHead.getD 1 .ECALL = .ADDI .x7 .x0 (BitVec.ofNat 12 0) from rfl] at hstep
    have W := step_ADDI hstep
    refine toFS 0 0 (by norm_num) (by rw [fsBlock_length]; split <;> norm_num)
      (pcS W.pc hpc (by norm_num) (by simp [fsOff, fsOffL]))
      ⟨c.w W (by decide) (by decide) (by decide), G, gok, MP.of_mem W.mem mp, ?_, nope (by decide),
        nope (by decide), nope (by decide), nope (by decide), nope (by decide)⟩
    rw [W.r (by decide), hx6 rfl]
    simp [cntP_zero]

theorem FS_step (K : Nat) {b j : Nat} {st nxt : MachineState} (hb : b < 510) (hj : j < (fsBlock (node b)).length)
    (hpc : st.pc.toNat = 4096 + 4 * (1053 + fsOff b + j)) (h : FSAt K b j st)
    (hstep : ordinaryStep st (.base (prog.getD (1053 + fsOff b + j) .ECALL)) = some nxt) : FNext K nxt := by
  obtain ⟨c, G, g⟩ := h
  rw [prog_fs hb hj] at hstep
  have hw := fs_word_lt hb hj
  obtain ⟨nr1, nr2⟩ := node_range hb
  have hlen := fsBlock_length (node b)
  have j8 : j < 8 := by rw [hlen] at hj; split at hj <;> omega
  have x6b : j ≤ 6 → (st.getReg .x6).toNat = 512 + 8 * cntP G b := fun hj6 => by
    have := g.x6
    rw [ite_eq_right (by omega)] at this
    exact this
  interval_cases j
  · rw [show (fsBlock (node b)).getD 0 .ECALL = .LBU .x28 .x20 (BitVec.ofNat 12 (2048 + node b)) from rfl] at hstep
    have W := step_LBU hstep
    have v : nxt.getReg .x28 = (b2 (C5.capMarked G (node b))).zeroExtend 64 := by
      rw [W.dest (by decide), mark_addr c.s4 (by omega), mb_eq, g.mp _ (by omega) (by omega), ite_eq_left (by omega)]
    refine toFS b 1 hb (by rw [hlen]; split <;> norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, ?_, fun _ => v,
        nope (by decide), nope (by decide), nope (by decide), nope (by decide)⟩
    rw [ite_eq_right (by decide)]
    exact (W.r (by decide)).trans (x6b (by norm_num))
  · rw [show (fsBlock (node b)).getD 1 .ECALL = .LBU .x29 .x20 (BitVec.ofNat 12 (2048 + node b / 2)) from rfl]
      at hstep
    have W := step_LBU hstep
    have v : nxt.getReg .x29 = (b2 (C5.capMarked G (node b / 2))).zeroExtend 64 := by
      rw [W.dest (by decide), mark_addr c.s4 (by omega), mb_eq, g.mp _ (by omega) (by omega), ite_eq_left (by omega)]
    refine toFS b 2 hb (by rw [hlen]; split <;> norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, ?_,
        fun _ => (W.other _ (by decide)).trans (g.x28 (Or.inl rfl)), fun _ => v, nope (by decide),
        nope (by decide), nope (by decide)⟩
    rw [ite_eq_right (by decide)]
    exact (W.r (by decide)).trans (x6b (by norm_num))
  · rw [show (fsBlock (node b)).getD 2 .ECALL = .SLTU .x30 .x28 .x29 from rfl] at hstep
    have W := step_SLTU hstep
    refine toFS b 3 hb (by rw [hlen]; split <;> norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, ?_, nope (by decide),
        nope (by decide), fun _ _ => ?_, nope (by decide), nope (by decide)⟩
    · rw [ite_eq_right (by decide)]
      exact (W.r (by decide)).trans (x6b (by norm_num))
    · show nxt.getReg .x30 = if (!C5.capMarked G (node b) && C5.capMarked G (node b / 2)) then 1 else 0
      rw [W.dest (by decide), g.x28 (Or.inr rfl), g.x29 rfl, sltu_b2]
  · rw [show (fsBlock (node b)).getD 3 .ECALL = .ADDI .x31 .x0 (BitVec.ofNat 12 (node b)) from rfl] at hstep
    have W := step_ADDI hstep
    refine toFS b 4 hb (by rw [hlen]; split <;> norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, ?_, nope (by decide),
        nope (by decide), fun _ _ => (W.other _ (by decide)).trans (g.x30 (by norm_num) (by norm_num)), fun _ => ?_,
        nope (by decide)⟩
    · rw [ite_eq_right (by decide)]
      exact (W.r (by decide)).trans (x6b (by norm_num))
    · rw [W.d (by decide), x0_zero, imm_lo_all _ nr2, BitVec.toNat_ofNat, two_pow_64]
      omega
  · rw [show (fsBlock (node b)).getD 4 .ECALL = .SD .x6 .x31 (BitVec.ofNat 12 0) from rfl] at hstep
    have e := step_SD hstep
    rw [show BitVec.ofNat 12 0 = 0#12 from rfl, sx0, BitVec.add_zero] at e
    subst e
    have x6v := x6b (by norm_num)
    have x31v : (st.getReg .x31).toNat = node b := g.x31a rfl
    have regs := reg_sd st (st.getReg .x6) (st.getReg .x31) (st.pc + 4)
    have g2 := G2_of_mem (mem_setPC _ (st.pc + 4)) (G2_setMem (x := st.getReg .x6) (v := st.getReg .x31) (by omega) c.g2)
    refine toFS b 5 hb (by rw [hlen]; split <;> norm_num) ((pc_next hpc (by omega)).trans (by omega))
      ⟨c.j regs g2, G, g.gok, fun m h1 h2 => ?_, ?_, nope (by decide), nope (by decide),
        fun _ _ => (getReg_sd _ _ _ _ _).trans (g.x30 (by norm_num) (by norm_num)), nope (by decide),
        nope (by decide)⟩
    · rw [mb_setPC, mb_setMem_high st h2 (by omega)]
      exact g.mp m h1 h2
    · rw [ite_eq_right (by decide), regs]
      exact x6v
  · rw [show (fsBlock (node b)).getD 5 .ECALL = .SLLI .x31 .x30 (BitVec.ofNat 6 3) from rfl] at hstep
    have W := step_SLLI hstep
    refine toFS b 6 hb (by rw [hlen]; split <;> norm_num) (pcS W.pc hpc (by omega) (by omega))
      ⟨c.w W (by decide) (by decide) (by decide), G, g.gok, MP.of_mem W.mem g.mp, ?_, nope (by decide),
        nope (by decide), fun _ h => nope (by decide) h, nope (by decide), fun _ => ?_⟩
    · rw [ite_eq_right (by decide)]
      exact (W.r (by decide)).trans (x6b (by norm_num))
    · rw [W.d (by decide), g.x30 (by norm_num) (by norm_num)]
      rcases fr G (node b) with _ | _ <;> decide
  · rw [show (fsBlock (node b)).getD 6 .ECALL = .ADD .x6 .x6 .x31 from rfl] at hstep
    have W := step_ADD hstep
    have x6v := x6b (by norm_num)
    have x31v : (st.getReg .x31).toNat = if fr G (node b) then 8 else 0 := g.x31 rfl
    have cl := cntP_le G b
    have x6n : reg nxt .x6 = 512 + 8 * cntP G (b + 1) := by
      rw [W.d (by decide), BitVec.toNat_add, x6v, x31v, cntP_succ G hb, two_pow_64]
      split <;> omega
    have c' := c.w W (by decide) (by decide) (by decide)
    have mp' := MP.of_mem W.mem g.mp
    by_cases hl : 256 ≤ node b
    · refine toFS b 7 hb (by rw [hlen, ite_eq_left hl]; norm_num) (pcS W.pc hpc (by omega) (by omega))
        ⟨c', G, g.gok, mp', ?_, nope (by decide), nope (by decide), fun _ h => nope (by decide) h,
          nope (by decide), nope (by decide)⟩
      rw [ite_eq_left rfl]
      exact x6n
    · exact fs_next K hb (by rw [hlen, ite_eq_right hl]) (pcS W.pc hpc (by omega) rfl) c' G g.gok mp' x6n
  · have hl : 256 ≤ node b := by rw [hlen] at hj; split at hj <;> omega
    rw [fsBlock_7 hl] at hstep
    have W := step_ADD hstep
    have x6n : reg st .x6 = 512 + 8 * cntP G (b + 1) := by
      have := g.x6
      rw [ite_eq_left rfl] at this
      exact this
    exact fs_next K hb (by rw [hlen, ite_eq_left hl]) (pcS W.pc hpc (by omega) rfl)
      (c.w W (by decide) (by decide) (by decide)) G g.gok (MP.of_mem W.mem g.mp) ((W.r (by decide)).trans x6n)

/-! ### The front invariant under one step -/

/-- **One ordinary step from the front region** stays in the front or enters the table region with
potential at most `90K + min(255, 8K)`. -/
theorem F_step (K : Nat) {st nxt : MachineState} {instr : Instruction} (h : FInv K st)
    (hf : fetch (GradedReferenceImage.submission.image .check) st = some instr) (hstep : ordinaryStep st instr = some nxt) :
    FNext K nxt := by
  have get : ∀ w, w < 5830 → st.pc.toNat = 4096 + 4 * w →
      ordinaryStep st (.base (prog.getD w .ECALL)) = some nxt := by
    intro w hw hpc
    rw [fetch_check st w hw hpc] at hf
    rw [← Option.some.inj hf] at hstep
    exact hstep
  rcases h with ⟨w, hw, hpc, hS⟩ | ⟨w, i, h1, h2, hpc, hP⟩ | ⟨n, j, h1, h2, hj, hpc, hM⟩ | ⟨j, hj, hpc, hH⟩ |
      ⟨b, j, hb, hj, hpc, hFS⟩
  · exact S_step K hw hpc hS (get w (by omega) hpc)
  · exact P_step K h1 h2 hpc hP (get w (by omega) hpc)
  · exact M_step K h1 h2 hj hpc hM (get _ (by omega) hpc)
  · exact H_step K hj hpc hH (get _ (by omega) hpc)
  · exact FS_step K hb hj hpc hFS (get _ (by have := fs_word_lt hb hj; omega) hpc)

/-- **No public call from the front region**: its only `ECALL` (word 12) has `t0 = 1`. -/
theorem F_noCall (K : Nat) {st : MachineState} (h : FInv K st)
    (hf : fetch (GradedReferenceImage.submission.image .check) st = some (.base .ECALL)) (hx5 : st.getReg .x5 = 0) : False := by
  have get : ∀ w, w < 5830 → st.pc.toNat = 4096 + 4 * w → prog.getD w .ECALL = .ECALL := by
    intro w hw hpc
    rw [fetch_check st w hw hpc] at hf
    exact Instruction.base.inj (Option.some.inj hf)
  rcases h with ⟨w, hw, hpc, hS⟩ | ⟨w, i, h1, h2, hpc, hP⟩ | ⟨n, j, h1, h2, hj, hpc, hM⟩ | ⟨j, hj, hpc, hH⟩ |
      ⟨b, j, hb, hj, hpc, hFS⟩
  · have e := get w (by omega) hpc
    rw [front_at (w := w) (by omega) rfl] at e
    interval_cases w
    all_goals try (cases e)
    have := hS.r5 (by norm_num)
    simp only [reg] at this
    rw [hx5] at this
    exact absurd this (by decide)
  · have e := get w (by omega) hpc
    rw [front_at (w := w) (by omega) rfl] at e
    interval_cases w <;> cases e
  · have e := get _ (by omega) hpc
    rw [prog_mp h1 h2 hj] at e
    interval_cases j <;> cases e
  · have e := get _ (by omega) hpc
    rw [prog_head hj] at e
    interval_cases j <;> cases e
  · have e := get _ (by have := fs_word_lt hb hj; omega) hpc
    rw [prog_fs hb hj] at e
    have hlen := fsBlock_length (node b)
    have j8 : j < 8 := by rw [hlen] at hj; split at hj <;> omega
    interval_cases j
    all_goals try (cases e)
    have hl : 256 ≤ node b := by rw [hlen] at hj; split at hj <;> omega
    rw [fsBlock_7 hl] at e
    cases e

end GradedParent.C6
