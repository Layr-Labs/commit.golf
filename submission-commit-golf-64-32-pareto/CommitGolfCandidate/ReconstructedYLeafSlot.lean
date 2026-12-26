import CommitGolfCandidate.ReconstructedYLeafExec

/-! # Lane Y leaf: one slot of each phase

Leaf `j` has its value at words `ent j .. ent j+32` and its heap slot at `loc j`.

* Phase A (`aStep`): `q = C(E[0:64))` to words `ent j-2 .. ent j+2`, `r = C(E[192:256))` to
  words `ent j+2 .. ent j+6`. `AData` records the result.
* Phase B (`bStep`): the salt words and the three tag bytes complete the window
  `ent j-1 .. ent j+24`, which is then exactly `yWindow` (`bWindow`); the permutation reply goes
  to the heap slot, `q[0:8)` is folded into its word 0 and its word 3 is tagged (`bHash_window`). -/

namespace CommitGolfCandidate.Reconstruction.YLeafSlot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype (Memory Words window writeWindow writeWord)
open LeafModel LeafContent CommitWindows YLeafBits YLeafExec

set_option maxRecDepth 8192

def ent (j : Nat) : Nat := 512 + 32*j
def loc (j : Nat) : Nat := heapBase + 4*j

theorem ent_eq (i : Index) : entryStart i = ent i.val := rfl
theorem loc_eq (i : Index) : location i = loc i.val := rfl

theorem bounds (j : Nat) (hj : j < 2^24) : 512 ≤ ent j ∧ ent j + 32 ≤ heapBase ∧
    heapBase ≤ loc j ∧ loc j + 25 < SaltTable.base ∧ 536871424 ≤ heapBase ∧ ent j + 32 ≤ 536871424 := by
  unfold ent loc heapBase SaltTable.base; omega

/-! ## Window writes -/

theorem ww_at {count : Nat} (mem : Memory) (start : Nat) (words : Words count) (w : Nat) (k : Fin count)
    (h : w = start + k.val) : writeWindow mem start words w = words k := by
  subst h
  unfold writeWindow
  rw [dif_pos (by omega)]
  congr 1; ext; simp

theorem ww_out {count : Nat} (mem : Memory) (start : Nat) (words : Words count) (w : Nat)
    (h : w < start ∨ start + count ≤ w) : writeWindow mem start words w = mem w := by
  unfold writeWindow
  rw [dif_neg (by omega)]

/-! ## Address arithmetic -/

theorem plus (base n : Nat) (imm : BitVec 12) (h : signExtend12 imm = wordAddress n) :
    wordAddress base + signExtend12 imm = wordAddress (base+n) := by rw [h,wordAddress_add]

theorem minus (base n : Nat) (imm : BitVec 12) (lo : n ≤ base)
    (h : wordAddress n + signExtend12 imm = 0) :
    wordAddress base + signExtend12 imm = wordAddress (base-n) := by
  calc
    _ = (wordAddress (base-n)+wordAddress n)+signExtend12 imm :=
      congrArg (·+signExtend12 imm) (by rw [← wordAddress_add,Nat.sub_add_cancel lo])
    _ = _ := by rw [BitVec.add_assoc,h]; exact BitVec.add_zero _

theorem byteAt (base off : Nat) (imm : BitVec 12) (h : signExtend12 imm = BitVec.ofNat 64 off) :
    wordAddress base + signExtend12 imm = BitVec.ofNat 64 (8*base+off) := by
  rw [h]; unfold wordAddress; rw [← BitVec.ofNat_add]

private theorem table_disp : ∀ r : Fin 256,
    BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+16*r.val)) = BitVec.ofNat 64 (16*r.val) ∧
    BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+16*r.val)+8) = BitVec.ofNat 64 (16*r.val+8) := by
  decide +kernel

private theorem heap_disp : ∀ r : Fin 128,
    BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+32*r.val)) = BitVec.ofNat 64 (32*r.val) := by
  decide +kernel

private theorem split_add (a b c : Nat) (imm : Word) (h : BitVec.ofNat 64 b + imm = BitVec.ofNat 64 c) :
    BitVec.ofNat 64 (a+b) + imm = BitVec.ofNat 64 (a+c) := by
  rw [BitVec.ofNat_add,BitVec.add_assoc,h,← BitVec.ofNat_add]

/-- The table pointer `x8 = T+2048+4096*(j/256)` with offset `tableOffset` addresses slot `j`. -/
theorem table_low (j slot : Nat) (hs : slot%256 = j%256) :
    BitVec.ofNat 64 (8*SaltTable.base+2048+4096*(j/256)) + signExtend12 (LeafCode.tableOffset slot) =
      wordAddress (SaltTable.base+2*j) := by
  have d : BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+16*(slot%256))) =
      BitVec.ofNat 64 (16*(slot%256)) := (table_disp ⟨slot%256,Nat.mod_lt _ (by decide)⟩).1
  unfold LeafCode.tableOffset
  rw [show 8*SaltTable.base+2048+4096*(j/256) = (8*SaltTable.base+4096*(j/256))+2048 by omega,
    split_add _ _ _ _ d]
  unfold wordAddress; congr 1; omega

theorem table_high (j slot : Nat) (hs : slot%256 = j%256) :
    BitVec.ofNat 64 (8*SaltTable.base+2048+4096*(j/256)) + signExtend12 (LeafCode.tableOffset slot+8) =
      wordAddress (SaltTable.base+2*j+1) := by
  have d : BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+16*(slot%256))+8) =
      BitVec.ofNat 64 (16*(slot%256)+8) := (table_disp ⟨slot%256,Nat.mod_lt _ (by decide)⟩).2
  unfold LeafCode.tableOffset
  rw [show 8*SaltTable.base+2048+4096*(j/256) = (8*SaltTable.base+4096*(j/256))+2048 by omega,
    split_add _ _ _ _ d]
  unfold wordAddress; congr 1; omega

theorem heap_slot (j slot : Nat) (hs : slot%128 = j%128) :
    BitVec.ofNat 64 (8*heapBase+2048+4096*(j/128)) + signExtend12 (LeafCode.heapOffset slot) =
      wordAddress (loc j) := by
  have d : BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (2048+32*(slot%128))) =
      BitVec.ofNat 64 (32*(slot%128)) := heap_disp ⟨slot%128,Nat.mod_lt _ (by decide)⟩
  unfold LeafCode.heapOffset
  rw [show 8*heapBase+2048+4096*(j/128) = (8*heapBase+4096*(j/128))+2048 by omega,
    split_add _ _ _ _ d]
  unfold wordAddress loc; congr 1; omega

/-! ## Phase A: the two compressions of slot `j` -/

def aQ (o : Oracle) (m : Model) (j : Nat) : Model :=
  compressM o ((m.set .x10 (wordAddress (ent j))).set .x12 (wordAddress (ent j - 2))) (ent j) (ent j - 2)

def aStep (o : Oracle) (m : Model) (j : Nat) : Model :=
  compressM o (((aQ o m j).set .x10 (wordAddress (ent j + 24))).set .x12 (wordAddress (ent j + 2)))
    (ent j + 24) (ent j + 2)

theorem aExec (o : Oracle) (m : Model) (j : Nat) (hj : j < 2^24)
    (x10 : m.reg .x10 = wordAddress (ent j - 8)) (x5 : m.reg .x5 = 0) (x11 : m.reg .x11 = 64)
    (x13 : m.reg .x13 = 0) : Exec o LeafCode.aOps m (aStep o m j) := by
  have lim := bounds j hj
  have big : ent j + 32 ≤ 2^33 := by unfold heapBase at lim; omega
  let a1 := m.set .x10 (wordAddress (ent j))
  let a2 := a1.set .x12 (wordAddress (ent j - 2))
  let a4 := (aQ o m j).set .x10 (wordAddress (ent j + 24))
  let a5 := a4.set .x12 (wordAddress (ent j + 2))
  have s1 : Exec o [.ADDI .x10 .x10 64] m a1 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    rw [x10,plus (ent j - 8) 8 64 rfl,Nat.sub_add_cancel (by omega)]))
  have s2 : Exec o [.ADDI .x12 .x10 4080] a1 a2 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    change wordAddress (ent j) + _ = _
    exact minus (ent j) 2 4080 (by omega) rfl))
  have s3 : Exec o [.ECALL] a2 (aQ o m j) :=
    compression o a2 (ent j) (ent j - 2) (by omega) (by omega) rfl rfl x5 x11 x13
  have s4 : Exec o [.ADDI .x10 .x10 192] (aQ o m j) a4 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    change wordAddress (ent j) + _ = _
    exact plus (ent j) 24 192 rfl))
  have s5 : Exec o [.ADDI .x12 .x10 3920] a4 a5 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    change wordAddress (ent j + 24) + _ = _
    rw [show ent j + 2 = ent j + 24 - 22 by omega]
    exact minus (ent j + 24) 22 3920 (by omega) rfl))
  have s6 : Exec o [.ECALL] a5 (aStep o m j) :=
    compression o a5 (ent j + 24) (ent j + 2) (by omega) (by omega) rfl rfl x5 x11 x13
  exact Exec.combine s1 (Exec.combine s2 (Exec.combine s3 (Exec.combine s4 (Exec.combine s5 s6))))

theorem aStep_reg (o : Oracle) (m : Model) (j : Nat) (x : Reg) (a : x ≠ .x10) (b : x ≠ .x12) :
    (aStep o m j).reg x = m.reg x := by
  simp only [aStep,aQ,compressM,Model.set,Ne.symm a,Ne.symm b,false_and,ite_false]

theorem aStep_x10 (o : Oracle) (m : Model) (j : Nat) : (aStep o m j).reg .x10 = wordAddress (ent j + 24) := by
  simp [aStep,aQ,compressM,Model.set]

theorem aStep_frame (o : Oracle) (m : Model) (j w : Nat) (h : w < ent j - 2 ∨ ent j + 6 ≤ w) :
    (aStep o m j).mem w = m.mem w := by
  show writeWindow (writeWindow m.mem (ent j - 2) _) (ent j + 2) _ w = _
  rw [ww_out _ _ _ _ (by omega),ww_out _ _ _ _ (by omega)]

def qOf (o : Oracle) (e : Entry) : BitVec 256 := cmp o (yQKey e)
def rOf (o : Oracle) (e : Entry) : BitVec 256 := cmp o (yRKey e)

/-- The phase A result of leaf `j` in memory: `q`, `r` and the untouched middle of the value. -/
structure AData (o : Oracle) (msg : Message) (mem : Memory) (j : Index) : Prop where
  q : ∀ k : Fin 4, mem (ent j.val - 2 + k.val) = (qOf o (msg j)).extractLsb' (64*k.val) 64
  r : ∀ k : Fin 4, mem (ent j.val + 2 + k.val) = (rOf o (msg j)).extractLsb' (64*k.val) 64
  mid : ∀ k : Fin 16, mem (ent j.val + 8 + k.val) = (msg j).extractLsb' (64*(k.val+8)) 64

theorem AData.q' {o msg mem j} (d : AData o msg mem j) (k : Nat) (hk : k < 4) :
    mem (ent j.val - 2 + k) = (qOf o (msg j)).extractLsb' (64*k) 64 := d.q ⟨k,hk⟩

theorem AData.r' {o msg mem j} (d : AData o msg mem j) (k : Nat) (hk : k < 4) :
    mem (ent j.val + 2 + k) = (rOf o (msg j)).extractLsb' (64*k) 64 := d.r ⟨k,hk⟩

theorem AData.mid' {o msg mem j} (d : AData o msg mem j) (k : Nat) (hk : k < 16) :
    mem (ent j.val + 8 + k) = (msg j).extractLsb' (64*(k+8)) 64 := d.mid ⟨k,hk⟩

theorem AData.frame {o : Oracle} {msg : Message} {mem mem' : Memory} {j : Index} (d : AData o msg mem j)
    (same : ∀ w, ent j.val - 2 ≤ w → w < ent j.val + 24 → mem' w = mem w) : AData o msg mem' j :=
  ⟨fun t => (same _ (by omega) (by have := t.isLt; omega)).trans (d.q t),
   fun t => (same _ (by omega) (by have := t.isLt; omega)).trans (d.r t),
   fun t => (same _ (by omega) (by have := t.isLt; omega)).trans (d.mid t)⟩

theorem aStep_data (o : Oracle) (msg : Message) (m : Model) (j : Index)
    (entry : window m.mem (entryStart j) = messageWords msg j) : AData o msg (aStep o m j.val).mem j := by
  have lim := bounds j.val j.isLt
  have word (t : Nat) (ht : t < 32) : m.mem (ent j.val + t) = (msg j).extractLsb' (64*t) 64 :=
    congrFun entry ⟨t,ht⟩
  let D1 := digestWords (cmp o (packKey (window m.mem (ent j.val))))
  have key1 : packKey (window m.mem (ent j.val)) = yQKey (msg j) :=
    packKey_slice (msg j) _ 0 (fun t => by
      rw [Nat.zero_add]; exact word t.val (by have := t.isLt; omega))
  have key2 : packKey (window (writeWindow m.mem (ent j.val - 2) D1) (ent j.val + 24)) = yRKey (msg j) :=
    packKey_slice (msg j) _ 24 (fun t => by
      have := t.isLt
      change writeWindow m.mem (ent j.val - 2) D1 (ent j.val + 24 + t.val) = _
      rw [ww_out _ _ _ _ (by omega),Nat.add_assoc]
      exact word (24+t.val) (by omega))
  have mem : (aStep o m j.val).mem = writeWindow (writeWindow m.mem (ent j.val - 2) D1) (ent j.val + 2)
      (digestWords (cmp o (packKey (window (writeWindow m.mem (ent j.val - 2) D1) (ent j.val + 24))))) := rfl
  rw [key2] at mem
  rw [mem]
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · have := t.isLt
    rw [ww_out _ _ _ _ (by omega),ww_at _ _ _ _ t rfl]
    change (cmp o (packKey (window m.mem (ent j.val)))).extractLsb' _ _ = _
    rw [key1]; rfl
  · rw [ww_at _ _ _ _ t rfl]; rfl
  · have := t.isLt
    rw [ww_out _ _ _ _ (by omega),ww_out _ _ _ _ (by omega),Nat.add_assoc,word _ (by omega)]
    congr 1; omega

/-! ## Phase B: salt, tags, permutation and feed-forward of slot `j` -/

def bLoad (m : Model) (j : Nat) : Model :=
  (((m.set .x10 (wordAddress (ent j - 1))).set .x12 (wordAddress (loc j))).set .x6
    (m.mem (SaltTable.base+2*j))).set .x7 (m.mem (SaltTable.base+2*j+1))

def bStore (m : Model) (j : Nat) : Model :=
  let a := (m.store (ent j + 6) (m.reg .x6)).store (ent j + 7) (m.reg .x7)
  let b := a.store (ent j + 1) (replaceByte (a.mem (ent j + 1)) 7 ((a.reg .x23).truncate 8))
  let c := b.store (ent j + 5) (replaceByte (b.mem (ent j + 5)) 7 ((b.reg .x24).truncate 8))
  let d := c.store (ent j + 7) (replaceByte (c.mem (ent j + 7)) 7 ((c.reg .x25).truncate 8))
  d.set .x23 (d.reg .x23 + 1)

def bFeed (m : Model) (j : Nat) : Model :=
  let a := (m.set .x6 (m.mem (ent j - 2))).set .x7 (m.mem (loc j))
  let b := a.set .x7 (a.reg .x7 ^^^ a.reg .x6)
  let c := b.store (loc j) (b.reg .x7)
  c.store (loc j + 3) (c.mem (loc j + 3) ||| 0xffff000000000000)

def bHash (o : Oracle) (m : Model) (j : Nat) : Model :=
  bFeed ((bStore (bLoad m j) j).permute o (ent j - 1) (loc j)) j

def bump8 (m : Model) (j : Nat) : Model :=
  if j%256 = 255 then
    let a := m.set .x8 (m.reg .x8 + m.reg .x22)
    a.set .x24 (a.reg .x24 + 1)
  else m

def bump19 (m : Model) (j : Nat) : Model :=
  if j%128 = 127 then m.set .x19 (m.reg .x19 + m.reg .x22) else m

def bStep (o : Oracle) (m : Model) (j : Nat) : Model := bump19 (bump8 (bHash o m j) j) j

/-- The registers phase B slot `j` reads. -/
structure BRegs (m : Model) (j : Nat) : Prop where
  ptr : m.reg .x10 = wordAddress (ent j - 33)
  table : m.reg .x8 = BitVec.ofNat 64 (8*SaltTable.base+2048+4096*(j/256))
  heap : m.reg .x19 = BitVec.ofNat 64 (8*heapBase+2048+4096*(j/128))
  mode : m.reg .x5 = 0
  len : m.reg .x11 = 200
  kind : m.reg .x13 = 1
  ones : m.reg .x17 = -1

theorem bOps_exec (o : Oracle) (m : Model) (j : Nat) (hj : j < 2^24) (r : BRegs m j) :
    Exec o (LeafCode.bOps (j%2048)) m (bHash o m j) := by
  have lim := bounds j hj
  have tbl : SaltTable.base+2^25 ≤ 2^33 := by unfold SaltTable.base; omega
  have tj : SaltTable.base+2*j+1 < 2^33 := by omega
  have h8 : j%2048%256 = j%256 := Nat.mod_mod_of_dvd _ (by decide)
  have h19 : j%2048%128 = j%128 := Nat.mod_mod_of_dvd _ (by decide)
  let b1 := m.set .x10 (wordAddress (ent j - 1))
  let b2 := b1.set .x12 (wordAddress (loc j))
  let b3 := b2.set .x6 (b2.mem (SaltTable.base+2*j))
  let b4 := b3.set .x7 (b3.mem (SaltTable.base+2*j+1))
  let b5 := b4.store (ent j + 6) (b4.reg .x6)
  let b6 := b5.store (ent j + 7) (b5.reg .x7)
  let b7 := b6.store (ent j + 1) (replaceByte (b6.mem (ent j + 1)) 7 ((b6.reg .x23).truncate 8))
  let b8 := b7.store (ent j + 5) (replaceByte (b7.mem (ent j + 5)) 7 ((b7.reg .x24).truncate 8))
  let b9 := b8.store (ent j + 7) (replaceByte (b8.mem (ent j + 7)) 7 ((b8.reg .x25).truncate 8))
  let b10 := b9.set .x23 (b9.reg .x23 + 1)
  let b11 := b10.permute o (ent j - 1) (loc j)
  let b12 := b11.set .x6 (b11.mem (ent j - 2))
  let b13 := b12.set .x7 (b12.mem (loc j))
  let b14 := b13.set .x7 (b13.reg .x7 ^^^ b13.reg .x6)
  let b15 := b14.store (loc j) (b14.reg .x7)
  have s1 : Exec o [.ADDI .x10 .x10 256] m b1 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
    rw [r.ptr,plus (ent j - 33) 32 256 rfl,show ent j - 33 + 32 = ent j - 1 by omega]))
  have s2 : Exec o [.ADDI .x12 .x19 (LeafCode.heapOffset (j%2048))] b1 b2 :=
    Exec.ofContract (LeafModel.addi _ _ _ _ _ _ (by
      change m.reg .x19 + _ = _
      rw [r.heap]; exact heap_slot j _ h19))
  have s3 : Exec o [.LD .x6 .x8 (LeafCode.tableOffset (j%2048))] b2 b3 :=
    Exec.ofContract (LeafModel.load _ _ _ _ _ _ (by omega) (by
      change m.reg .x8 + _ = _
      rw [r.table]; exact table_low j _ h8))
  have s4 : Exec o [.LD .x7 .x8 (LeafCode.tableOffset (j%2048)+8)] b3 b4 :=
    Exec.ofContract (LeafModel.load _ _ _ _ _ _ (by omega) (by
      change m.reg .x8 + _ = _
      rw [r.table]; exact table_high j _ h8))
  have s5 : Exec o [.SD .x10 .x6 56] b4 b5 :=
    Exec.ofContract (LeafModel.store _ _ _ _ _ (ent j + 6) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [plus (ent j - 1) 7 56 rfl,show ent j - 1 + 7 = ent j + 6 by omega]))
  have s6 : Exec o [.SD .x10 .x7 64] b5 b6 :=
    Exec.ofContract (LeafModel.store _ _ _ _ _ (ent j + 7) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [plus (ent j - 1) 8 64 rfl,show ent j - 1 + 8 = ent j + 7 by omega]))
  have s7 : Exec o [.SB .x10 .x23 23] b6 b7 :=
    Exec.ofContract (storeTop _ _ _ _ _ (ent j + 1) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [byteAt (ent j - 1) 23 23 rfl,show 8*(ent j - 1)+23 = 8*(ent j + 1)+7 by omega]))
  have s8 : Exec o [.SB .x10 .x24 55] b7 b8 :=
    Exec.ofContract (storeTop _ _ _ _ _ (ent j + 5) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [byteAt (ent j - 1) 55 55 rfl,show 8*(ent j - 1)+55 = 8*(ent j + 5)+7 by omega]))
  have s9 : Exec o [.SB .x10 .x25 71] b8 b9 :=
    Exec.ofContract (storeTop _ _ _ _ _ (ent j + 7) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [byteAt (ent j - 1) 71 71 rfl,show 8*(ent j - 1)+71 = 8*(ent j + 7)+7 by omega]))
  have s10 : Exec o [.ADDI .x23 .x23 1] b9 b10 := Exec.ofContract (LeafModel.addi _ _ _ _ _ _ rfl)
  have s11 : Exec o [.ECALL] b10 b11 :=
    Exec.ofContract (LeafModel.permutation _ _ _ _ (by omega) (by omega) rfl rfl r.mode r.len r.kind)
  have s12 : Exec o [.LD .x6 .x10 4088] b11 b12 :=
    Exec.ofContract (LeafModel.load _ _ _ _ _ (ent j - 2) (by omega) (by
      change wordAddress (ent j - 1) + _ = _
      rw [minus (ent j - 1) 1 4088 (by omega) rfl,show ent j - 1 - 1 = ent j - 2 by omega]))
  have s13 : Exec o [.LD .x7 .x12 0] b12 b13 :=
    Exec.ofContract (LeafModel.load _ _ _ _ _ (loc j) (by omega) (BitVec.add_zero _))
  have s14 : Exec o [.XOR .x7 .x7 .x6] b13 b14 := Exec.ofContract (xorReg _ _ _ _ _)
  have s15 : Exec o [.SD .x12 .x7 0] b14 b15 :=
    Exec.ofContract (LeafModel.store _ _ _ _ _ (loc j) (by omega) (BitVec.add_zero _))
  have s16 : Exec o [.SH .x12 .x17 30] b15 (bHash o m j) :=
    Exec.ofContract (LeafModel.markHalf _ _ _ _ _ (loc j + 3) (by omega) (by
      change wordAddress (loc j) + _ = _
      rw [byteAt (loc j) 30 30 rfl,show 8*loc j+30 = 8*(loc j + 3)+6 by omega]) r.ones)
  exact Exec.combine s1 (Exec.combine s2 (Exec.combine s3 (Exec.combine s4 (Exec.combine s5
    (Exec.combine s6 (Exec.combine s7 (Exec.combine s8 (Exec.combine s9 (Exec.combine s10
    (Exec.combine s11 (Exec.combine s12 (Exec.combine s13 (Exec.combine s14 (Exec.combine s15 s16))))))))))))))

theorem bump_exec (o : Oracle) (m : Model) (j : Nat) :
    Exec o (LeafCode.bumps (j%2048)) m (bump19 (bump8 m j) j) := by
  have h8 : j%2048%256 = j%256 := Nat.mod_mod_of_dvd _ (by decide)
  have h19 : j%2048%128 = j%128 := Nat.mod_mod_of_dvd _ (by decide)
  unfold LeafCode.bumps
  rw [h8,h19]
  have first : Exec o (if j%256 = 255 then [.ADD .x8 .x8 .x22, .ADDI .x24 .x24 1] else []) m (bump8 m j) := by
    unfold bump8; split
    · exact Exec.combine (Exec.ofContract (addReg _ _ _ _ _)) (Exec.ofContract (LeafModel.addi _ _ _ _ _ _ rfl))
    · exact Exec.empty _ _
  have second : Exec o (if j%128 = 127 then [.ADD .x19 .x19 .x22] else []) (bump8 m j)
      (bump19 (bump8 m j) j) := by
    unfold bump19; split
    · exact Exec.ofContract (addReg _ _ _ _ _)
    · exact Exec.empty _ _
  exact Exec.combine first second

theorem bExec (o : Oracle) (m : Model) (j : Nat) (hj : j < 2^24) (r : BRegs m j) :
    Exec o (LeafCode.bBody (j%2048)) m (bStep o m j) :=
  Exec.combine (bOps_exec o m j hj r) (bump_exec o (bHash o m j) j)

/-! ### Registers after a phase B slot -/

theorem bHash_reg (o : Oracle) (m : Model) (j : Nat) (x : Reg) (a : x ≠ .x6) (b : x ≠ .x7)
    (c : x ≠ .x10) (d : x ≠ .x12) (e : x ≠ .x23) : (bHash o m j).reg x = m.reg x := by
  simp only [bHash,bFeed,bStore,bLoad,Model.store,Model.permute,Model.set,Ne.symm a,Ne.symm b,
    Ne.symm c,Ne.symm d,Ne.symm e,false_and,ite_false]

theorem bHash_x10 (o : Oracle) (m : Model) (j : Nat) : (bHash o m j).reg .x10 = wordAddress (ent j - 1) := by
  simp [bHash,bFeed,bStore,bLoad,Model.store,Model.permute,Model.set]

theorem bHash_x23 (o : Oracle) (m : Model) (j : Nat) : (bHash o m j).reg .x23 = m.reg .x23 + 1 := by
  simp [bHash,bFeed,bStore,bLoad,Model.store,Model.permute,Model.set]

theorem bStep_reg (o : Oracle) (m : Model) (j : Nat) (x : Reg) (a : x ≠ .x6) (b : x ≠ .x7)
    (c : x ≠ .x10) (d : x ≠ .x12) (e : x ≠ .x23) (f : x ≠ .x8) (g : x ≠ .x24) (h : x ≠ .x19) :
    (bStep o m j).reg x = m.reg x := by
  have base := bHash_reg o m j x a b c d e
  unfold bStep bump19 bump8
  split <;> split <;> simp only [Model.set,Ne.symm f,Ne.symm g,Ne.symm h,false_and,ite_false,base]

theorem bStep_x10 (o : Oracle) (m : Model) (j : Nat) : (bStep o m j).reg .x10 = wordAddress (ent j - 1) := by
  have base := bHash_x10 o m j
  unfold bStep bump19 bump8
  split <;> split <;> simp [Model.set,base]

theorem bStep_x23 (o : Oracle) (m : Model) (j : Nat) : (bStep o m j).reg .x23 = m.reg .x23 + 1 := by
  have base := bHash_x23 o m j
  unfold bStep bump19 bump8
  split <;> split <;> simp [Model.set,base]

theorem bStep_x8 (o : Oracle) (m : Model) (j : Nat) :
    (bStep o m j).reg .x8 = if j%256 = 255 then m.reg .x8 + m.reg .x22 else m.reg .x8 := by
  have h8 := bHash_reg o m j .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := bHash_reg o m j .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases c1 : j%256 = 255 <;> by_cases c2 : j%128 = 127 <;>
    simp [bStep,bump19,bump8,Model.set,c1,c2,h8,h22]

theorem bStep_x24 (o : Oracle) (m : Model) (j : Nat) :
    (bStep o m j).reg .x24 = if j%256 = 255 then m.reg .x24 + 1 else m.reg .x24 := by
  have h24 := bHash_reg o m j .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases c1 : j%256 = 255 <;> by_cases c2 : j%128 = 127 <;>
    simp [bStep,bump19,bump8,Model.set,c1,c2,h24]

theorem bStep_x19 (o : Oracle) (m : Model) (j : Nat) :
    (bStep o m j).reg .x19 = if j%128 = 127 then m.reg .x19 + m.reg .x22 else m.reg .x19 := by
  have h19 := bHash_reg o m j .x19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := bHash_reg o m j .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := bHash_reg o m j .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases c1 : j%256 = 255 <;> by_cases c2 : j%128 = 127 <;>
    simp [bStep,bump19,bump8,Model.set,c1,c2,h8,h19,h22]

/-! ### Memory after a phase B slot -/

theorem bStep_mem (o : Oracle) (m : Model) (j : Nat) : (bStep o m j).mem = (bHash o m j).mem := by
  unfold bStep bump19 bump8
  split <;> split <;> rfl

section stores
variable (m : Model) (j : Nat)

theorem bStore_e1 : (bStore (bLoad m j) j).mem (ent j + 1) =
    replaceByte (m.mem (ent j + 1)) 7 ((m.reg .x23).truncate 8) := by
  simp [bStore,bLoad,Model.store,Model.set,writeWord]

theorem bStore_e5 : (bStore (bLoad m j) j).mem (ent j + 5) =
    replaceByte (m.mem (ent j + 5)) 7 ((m.reg .x24).truncate 8) := by
  simp [bStore,bLoad,Model.store,Model.set,writeWord]

theorem bStore_e6 : (bStore (bLoad m j) j).mem (ent j + 6) = m.mem (SaltTable.base+2*j) := by
  simp [bStore,bLoad,Model.store,Model.set,writeWord]

theorem bStore_e7 : (bStore (bLoad m j) j).mem (ent j + 7) =
    replaceByte (m.mem (SaltTable.base+2*j+1)) 7 ((m.reg .x25).truncate 8) := by
  simp [bStore,bLoad,Model.store,Model.set,writeWord]

theorem bStore_other (w : Nat) (h1 : w ≠ ent j + 1) (h5 : w ≠ ent j + 5) (h6 : w ≠ ent j + 6)
    (h7 : w ≠ ent j + 7) : (bStore (bLoad m j) j).mem w = m.mem w := by
  simp [bStore,bLoad,Model.store,Model.set,writeWord,h1,h5,h6,h7]

end stores

theorem bFeed_mem (m : Model) (j w : Nat) : (bFeed m j).mem w =
    if w = loc j + 3 then m.mem (loc j + 3) ||| 0xffff000000000000
    else if w = loc j then m.mem (loc j) ^^^ m.mem (ent j - 2) else m.mem w := by
  by_cases h3 : w = loc j + 3
  · subst h3
    simp [bFeed,Model.store,Model.set,writeWord]
  · by_cases h0 : w = loc j
    · subst h0
      simp [bFeed,Model.store,Model.set,writeWord]
    · simp [bFeed,Model.store,Model.set,writeWord,h3,h0]

theorem bHash_frame (o : Oracle) (m : Model) (j w : Nat) (h1 : w ≠ ent j + 1) (h5 : w ≠ ent j + 5)
    (h6 : w ≠ ent j + 6) (h7 : w ≠ ent j + 7) (hl : w < loc j ∨ loc j + 25 ≤ w) :
    (bHash o m j).mem w = m.mem w := by
  unfold bHash
  rw [bFeed_mem,if_neg (by omega),if_neg (by omega)]
  show writeWindow _ (loc j) _ w = _
  rw [ww_out _ _ _ _ hl,bStore_other m j w h1 h5 h6 h7]

private theorem trunc8 (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

private theorem salt_low (x : BitVec 128) : (x.setWidth 120).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [hb,show b < 120 by omega]

/-- The completed window of slot `j` is the Y permutation input. -/
theorem bWindow (o : Oracle) (k : SaltTable.Key) (msg : Message) (m : Model) (j : Index)
    (d : AData o msg m.mem j) (table : SaltTable.Region m.mem k)
    (tagA : m.reg .x23 = BitVec.ofNat 64 j.val) (tagB : m.reg .x24 = BitVec.ofNat 64 (j.val/256))
    (tagC : m.reg .x25 = BitVec.ofNat 64 (j.val/65536)) :
    packBuffer (window (bStore (bLoad m j.val) j.val).mem (ent j.val - 1)) =
      yWindow j (SaltTable.salt k j) (qOf o (msg j)) (rOf o (msg j)) (yMid (msg j)) := by
  have lim := bounds j.val j.isLt
  apply pack_eq
  intro ⟨i,hi⟩
  change (bStore (bLoad m j.val) j.val).mem (ent j.val - 1 + i) =
    (yWindow j (SaltTable.salt k j) (qOf o (msg j)) (rOf o (msg j)) (yMid (msg j))).extractLsb' (64*i) 64
  rcases (show i < 2 ∨ i = 2 ∨ (3 ≤ i ∧ i < 6) ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ (9 ≤ i ∧ i < 25) by omega)
    with h|h|h|h|h|h|h
  · rw [bStore_other m j.val _ (by omega) (by omega) (by omega) (by omega),
      show ent j.val - 1 + i = ent j.val - 2 + (i+1) by omega,d.q' (i+1) (by omega),yw_q _ _ _ _ _ i h]
  · subst h
    rw [show ent j.val - 1 + 2 = ent j.val + 1 by omega,bStore_e1,tagA,trunc8,
      show ent j.val + 1 = ent j.val - 2 + 3 by omega,d.q' 3 (by decide),
      show 64*2 = 128 by rfl,yw_a] <;> rfl
  · rw [bStore_other m j.val _ (by omega) (by omega) (by omega) (by omega),
      show ent j.val - 1 + i = ent j.val + 2 + (i-3) by omega,d.r' (i-3) (by omega),yw_r _ _ _ _ _ i h.1 h.2]
  · subst h
    rw [show ent j.val - 1 + 6 = ent j.val + 5 by omega,bStore_e5,tagB,trunc8,
      show ent j.val + 5 = ent j.val + 2 + 3 by omega,d.r' 3 (by decide),
      show 64*6 = 384 by rfl,yw_b] <;> rfl
  · subst h
    rw [show ent j.val - 1 + 7 = ent j.val + 6 by omega,bStore_e6,(table j).1,
      show 64*7 = 448 by rfl,yw_s]
    exact (salt_low (k j)).symm
  · subst h
    rw [show ent j.val - 1 + 8 = ent j.val + 7 by omega,bStore_e7,(table j).2,tagC,trunc8,
      show 64*8 = 512 by rfl]
    refine (yw_c _ _ _ _ _ _ ?_).symm
    intro b hb
    simp [SaltTable.word1,SaltTable.salt,hb,show b < 64 by omega,show 64+b < 120 by omega]
  · rw [bStore_other m j.val _ (by omega) (by omega) (by omega) (by omega),
      show ent j.val - 1 + i = ent j.val + 8 + (i-9) by omega,d.mid' (i-9) (by omega),
      yw_mid _ _ _ _ _ i h.1 h.2]
    unfold yMid
    rw [nested _ (by omega)]
    congr 1; omega

/-- Phase B of slot `j` stores the marked Y reply in the heap slot of leaf `j`. -/
theorem bHash_window (o : Oracle) (k : SaltTable.Key) (msg : Message) (m : Model) (j : Index)
    (d : AData o msg m.mem j) (table : SaltTable.Region m.mem k)
    (tagA : m.reg .x23 = BitVec.ofNat 64 j.val) (tagB : m.reg .x24 = BitVec.ofNat 64 (j.val/256))
    (tagC : m.reg .x25 = BitVec.ofNat 64 (j.val/65536)) :
    window (bHash o m j.val).mem (location j) = markedReply (lastReply o k msg j) := by
  have lim := bounds j.val j.isLt
  let ms := (bStore (bLoad m j.val) j.val).mem
  let W := yWindow j (SaltTable.salt k j) (qOf o (msg j)) (rOf o (msg j)) (yMid (msg j))
  have pin := bWindow o k msg m j d table tagA tagB tagC
  have M : ((bStore (bLoad m j.val) j.val).permute o (ent j.val - 1) (loc j.val)).mem =
      writeWindow ms (loc j.val) (replyWords (prm o W)) := by
    show writeWindow ms (loc j.val) (replyWords (o.permutation (packBuffer (window ms (ent j.val - 1))))) = _
    rw [pin]; rfl
  have lr : lastReply o k msg j = BitVec.xor (prm o W) (yFeed (qOf o (msg j))) := rfl
  have q0 : ms (ent j.val - 2) = YGate.ffOf (qOf o (msg j)) := by
    exact (bStore_other m j.val (ent j.val - 2) (by omega) (by omega) (by omega) (by omega)).trans
      (d.q' 0 (by decide))
  funext ⟨i,hi⟩
  change (bHash o m j.val).mem (loc j.val + i) = markedReply (lastReply o k msg j) ⟨i,hi⟩
  unfold bHash markedReply
  rw [bFeed_mem,M,lr]
  dsimp only
  rw [reply_feed]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h|h|h|h <;> subst h
  · rw [if_neg (show ¬ loc j.val + 0 = loc j.val + 3 by omega),if_pos (show loc j.val + 0 = loc j.val by omega),
      ww_at ms (loc j.val) _ (loc j.val) ⟨0,by decide⟩ (by simp),
      ww_out ms (loc j.val) _ (ent j.val - 2) (by omega),q0] <;> rfl
  · rw [if_neg (show ¬ loc j.val + 1 = loc j.val + 3 by omega),if_neg (show ¬ loc j.val + 1 = loc j.val by omega),
      ww_at ms (loc j.val) _ (loc j.val + 1) ⟨1,by decide⟩ rfl] <;> rfl
  · rw [if_neg (show ¬ loc j.val + 2 = loc j.val + 3 by omega),if_neg (show ¬ loc j.val + 2 = loc j.val by omega),
      ww_at ms (loc j.val) _ (loc j.val + 2) ⟨2,by decide⟩ rfl] <;> rfl
  · rw [if_pos (show loc j.val + 3 = loc j.val + 3 from rfl),
      ww_at ms (loc j.val) _ (loc j.val + 3) ⟨3,by decide⟩ rfl] <;> rfl

end CommitGolfCandidate.Reconstruction.YLeafSlot
