import CommitGolfCandidate.C20B.Cached
import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Rebuild the transient height-seven node from two stored height-six roots. -/
theorem seven_children {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (stored : Stored r.2 s) :
    GradedParent.C2.T.Rows.narrowStore (combine o.compression (readBuffer s (sevenX i.val) 32)
      (readBuffer s (sevenX i.val+32) 32)) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < 16777216 := i.isLt
  obtain ⟨a,b⟩ := xor_parts ((LENGTH+i.val)/2^7)
  obtain ⟨c,d⟩ := xor_parts (i.val/128)
  set j := ((LENGTH+i.val)/2^7) ^^^ 1
  have lo : 131072 ≤ j := by omega
  have hi : j < 262144 := by omega
  rw [show sevenX i.val = 4311744512+nodeOff (2*j) by unfold sevenX nodeOff;omega,
    show 4311744512+nodeOff (2*j)+32 = 4311744512+nodeOff (2*j+1) by unfold nodeOff;omega,
    stored.heapAt o.compression _ (by omega) (by omega),stored.heapAt o.compression _ (by omega) (by omega),
    read_node ok.2 (2*j) (by omega) (by unfold TagClass;omega),
    read_node ok.2 (2*j+1) (by omega) (by unfold TagClass;omega),
    read_node ok.2 j (by omega) (by unfold TagClass;omega)]
  conv_rhs => rw [gradedHeap,dite_eq_left ⟨by omega,by omega⟩,ite_eq_right (by omega),
    ite_eq_left (by omega : j < LENGTH/2),ite_eq_left (by omega : j < 524288)]

/-- Everything except the scratch digest window and temporary registers stays put. -/
structure Reload (s t : MachineState) (y : Nat) : Prop where
  keep : Keep s t
  mem : ∀ z : Word, (z.toNat < y ∨ y+32 ≤ z.toNat) → t.mem z = s.mem z
  x2 : t.getReg .x2 = s.getReg .x2
  x15 : t.getReg .x15 = s.getReg .x15
  x22 : t.getReg .x22 = s.getReg .x22
  x24 : t.getReg .x24 = s.getReg .x24

theorem Reload.frame {s t : MachineState} {y : Nat} (k : Reload s t y) (hy : proofBase ≤ y) :
    Frame s t :=
  ⟨k.keep.save.rest,fun z lo hi => k.mem z (Or.inl (by omega))⟩

theorem Reload.stream {s t : MachineState} {y : Nat} (k : Reload s t y) {lag b : Nat} {fs : Fields}
    (str : StreamsL lag (shadow s) b fs) (room : Room b fs)
    (hfast : fastEnd fs ≤ y) (hslow : y+32 ≤ b) : StreamsL lag (shadow t) b fs := by
  have c := str.cursor
  have hfast_mem (x : Nat) (lo : proofBase ≤ x) (hi : x < fastEnd fs) :
      wordAt (shadow t) x = wordAt (shadow s) x := by
    have hyx : x < y := by omega
    have hx64 : x < 2^64 := by
      have h := room.fast
      unfold Window at h
      omega
    unfold wordAt MachineState.getMem
    rw [shadow_mem,shadow_mem]
    exact k.mem (bv x) (Or.inl (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  have hslow_mem (x : Nat) (lo : b ≤ x) (hi : x < cursorAt b (slowBits fs)) :
      wordAt (shadow t) x = wordAt (shadow s) x := by
    have hyx : y+32 ≤ x := by omega
    have hx64 : x < 2^64 := by
      have h := room.slow
      unfold Window slowEnd at h
      omega
    unfold wordAt MachineState.getMem
    rw [shadow_mem,shadow_mem]
    exact k.mem (bv x) (Or.inr (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  have fastW : Written (shadow t) proofBase (fastBits fs) := by
    apply str.fast.move
    intro x lo hi
    exact hfast_mem x lo hi
  have slowW : Written (shadow t) b (slowBits fs) := by
    apply str.slow.move
    intro x lo hi
    exact hslow_mem x lo hi
  have h24 : (shadow t).getReg .x24 = (shadow s).getReg .x24 :=
    (shadow_reg t (by decide)).trans (k.x24.trans (shadow_reg s (by decide)).symm)
  have h15 : (shadow t).getReg .x15 = (shadow s).getReg .x15 :=
    (shadow_reg t (by decide)).trans (k.x15.trans (shadow_reg s (by decide)).symm)
  have h22 : (shadow t).getReg .x22 = (shadow s).getReg .x22 :=
    (shadow_reg t (by decide)).trans (k.x22.trans (shadow_reg s (by decide)).symm)
  have h23 : (shadow t).getReg .x23 = (shadow s).getReg .x23 :=
    (shadow_x23 t).trans (k.x2.trans (shadow_x23 s).symm)
  refine ⟨fastW,slowW,?_,?_⟩
  · rw [h24]; exact str.carry
  · exact ⟨h15.trans c.fast,h22.trans c.slow,h23.trans c.used⟩

theorem compress_cutWide (o : Oracle) {s : MachineState} {p x y n : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (row : Row x y n s)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y+40 ≤ 68719476736) :
    FixedCut o s 1 8 1 (fun t => At (p+1) t ∧ RowResult s t y
      (combine o.compression (readBuffer s x 32) (readBuffer s (x+32) 32))) := by
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op row.tag
    (compression_inputP row.source row.bytes row.dst row.kind xa ya xb yb)).imp
  rintro _ rfl
  rw [row.dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

theorem reload_seven {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (pc : At 3256 s) (base : BlockCursor s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661168#64) (idx : s.getReg .x19 = bv i.val)
    {e : Nat} (h15 : s.getReg .x15 = bv e) (aw : Window (e+200)) :
    Reaches o s (fun t => At 3265 t ∧ Reload s t (e+200) ∧ t.getReg .x0 = bv 0 ∧
      t.getReg .x12 = bv (e+200) ∧
      GradedParent.C2.T.Rows.narrowStore (readBuffer t (e+200) 32) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1)) := by
  let j := s
  refine (cache_fixed_walk o (seven_walk pc)).reaches.bind ?_
  rintro _ rfl
  let t := sevenState j
  have pt : At 3264 t := rfl
  have rr := seven_row (s:=j) h15 base tag len kind x4 x8
  have il : i.val < 16777216 := i.isLt
  have half := (xor_parts (i.val/128)).1
  have eq : (j.getReg .x19).toNat = i.val := by
    change (s.getReg .x19).toNat = _;rw [idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at rr
  have kt : Keep s t := ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have st : Stored r.2 t := fun z a h => stored z a h
  apply (compress_cutWide o pt (by decide +kernel) rr (by unfold sevenX;omega) aw.2.2
    (by unfold sevenX;omega) aw.2.1).reaches.imp
  rintro v ⟨pv,hv⟩
  have hmemv : ∀ z : Word, (z.toNat < e+200 ∨ (e+200)+32 ≤ z.toNat) → v.mem z = s.mem z := by
    intro z hz
    have hvz := hv.2.2 z hz
    simpa only [t,j,sevenState_mem] using hvz
  have prot : Protect t v := fun z lo hi => by
    apply hv.2.2 z (Or.inl _)
    have := aw.1
    omega
  have sm : SameRegs t v := ⟨prot,hv.2.1⟩
  refine ⟨pv,⟨kt.trans sm.stable.keepR,hmemv,
    sm.reg .x2,sm.reg .x15,sm.reg .x22,sm.reg .x24⟩,rfl,?_,?_⟩
  · exact (hv.2.1 .x12).trans rr.dst
  · exact (congrArg GradedParent.C2.T.Rows.narrowStore hv.1).trans (seven_children ok i st)

end C20B
