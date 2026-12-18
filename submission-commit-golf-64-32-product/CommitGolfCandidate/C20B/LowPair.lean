import CommitGolfCandidate.C20B.Low
import CommitGolfCandidate.C20B.FieldCutAB

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! Lower levels in pairs. Both levels' rows are built first (the lower level's row
survives because the upper level is written strictly above it), then the two siblings
are written by the paired `fieldA`/`fieldB` writers. The lower level's sibling is
addressed from the upper level's base (`LocOff … d`). -/

theorem HeapRow.keep {td : TD} {o : Oracle} {s v : MachineState} {x j n : Nat}
    (h : HeapRow td o s x j n) (al : x%8=0) (lim : x+32*n ≤ 8192)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : HeapRow td o v x j n := by
  have m : Away s v proofBase (2^64) := by
    intro z hz
    apply keep z
    have := z.isLt
    omega
  intro k hk
  rw [m.digest (x := x+32*k) (by omega) (by omega) (Or.inl (by unfold proofBase; omega))]
  exact h k hk

theorem HeapRow.away {td : TD} {o : Oracle} {s v : MachineState} {x j n y size : Nat}
    (h : HeapRow td o s x j n) (al : x%8=0) (lim : x+32*n ≤ y) (ylim : y ≤ 8192) (aw : Away s v y size) :
    HeapRow td o v x j n := by
  intro k hk
  rw [aw.digest (x := x+32*k) (by omega) (by omega) (Or.inl (by omega))]
  exact h k hk

theorem prepare_cfg (o : Oracle) (td : TD) (i : Index) {x y n : Nat} {s : MachineState}
    (size : n ≤ 16) (nlo : 2 ≤ n) (al : x%8=0)
    (adj : x+64*n=y) (lim : y ≤ 8192) (pre : Layer td o i x (2*n) s) :
    Config td o i y n 64 1 (seq s prepJ) := by
  have h : Ready x y s := by rw [← adj,show x+64*n=x+32*(2*n) by omega]; exact pre.ready
  have X : s.getReg .x26 + signExtend12 0 = bv x := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.base]
  have Y : s.getReg .x12 + signExtend12 0 = bv y := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.dst]
  have ch := pre.pick
  have row := pre.row
  rw [show groupBase i (2*n)=2*groupBase i n by unfold groupBase; ring] at row
  have lt : i.val < 16777216 := i.isLt
  have lo := Nat.mul_le_mul (show 262144 ≤ 262144+i.val/64 by omega) nlo
  have hi := Nat.mul_le_mul (show 262144+i.val/64 ≤ 524287 by omega) size
  have ins := row.inputs al adj lim (by unfold groupBase;omega)
    (by unfold groupBase;have : LENGTH=16777216 := rfl;omega)
  exact ⟨⟨⟨h.tag,h.trap,ch.env.pairs,h.idx⟩,ch.idx⟩,⟨h.tag,h.trap,h.idx,h.bytes,h.kind,Y,h.dst⟩,
    x,_,row_any _ _ h.tag X h.bytes h.dst h.kind,ins⟩

/-- Moves and rows of one level; the level below stays readable. -/
theorem rows_keep (o : Oracle) (td : TD) (i : Index) {p x y n : Nat}
    (prep : covers p prepJ = true) (rows : covers (p+2) (rowsU 64 1 n) = true)
    (size : n+1 ≤ 16) (nlo : 2 ≤ n+1) (al : x%8=0) (adj : x+64*(n+1)=y) (lim : y+32*(n+1) ≤ 8192) :
    Stage o td (Layer td o i x (2*(n+1)))
      (fun s => Layer td o i y (n+1) s ∧ HeapRow td o s x (groupBase i (2*(n+1))) (2*(n+1)))
      p (p+4*n+5) [] := by
  intro s b fs pc pre stored stream room
  rw [List.append_nil] at room ⊢
  have ok : linearOK s prepJ := by
    simp only [prepJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have cfg := prepare_cfg o td i (s := s) size nlo al adj (by omega) pre
  have c := stream.cursor
  refine (fixedStraight pc prep ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have rs : Rest s (seq s prepJ) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ts : Streams (seq s prepJ) b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  obtain ⟨x',c',row',ins⟩ := cfg.src
  have ya : y%8=0 := by omega
  apply (rebuild_rowsU o td (by decide) (by decide) (by decide) (by decide) n rows pt ts.cursor row' ya lim ins).reaches.imp
  rintro v ⟨pv,sv,dst,cur,cv,keep,out⟩
  have ch := cfg.pick
  rw [show p+2+(3+1)*n+(2+1) = p+4*n+5 by ring] at pv
  have mem : Away s v y (32*(n+1)) := fun z hz => (keep z hz).trans rfl
  refine ⟨pv,⟨⟨⟨ch.env.move sv.rest sv.x19,sv.x19.trans ch.idx⟩,cfg.ready.saved sv dst,out⟩,
    pre.row.away al (by omega) (by omega) mem⟩,
    ⟨rs.trans sv.rest,fun z lo _ => mem z (Or.inr (by omega))⟩,?_⟩
  exact ts.move room (fun z lo => keep z (Or.inr (by unfold proofBase at lo;omega))) cur cv

theorem off_ptr {code : List Instr} {h : BitVec 6} {m d : Nat} (lc : LocOff code h m d)
    {s : MachineState} (i : Index) {x n : Nat} (idx : s.getReg .x19 = bv i.val)
    (base : s.getReg .x26 = bv (x+d)) (hi : h.toNat ≤ 5)
    (width : n = 2^(6-h.toNat)) (hm : m = n-1) :
    (seq s code).getReg .x27 = bv (x+32*localIndex i h.toNat n) := by
  let z := ((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have nb : n ≤ 64 := by rw [width]; exact Nat.pow_le_pow_right (by decide) (by omega : 6-h.toNat ≤ 6)
  have val : z.toNat = localIndex i h.toNat n := by
    have lt : i.val < 16777216 := i.isLt
    unfold z
    rw [hm,BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,idx,
      smallOff (by omega),bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
      Nat.shiftRight_eq_div_pow,width,Nat.and_two_pow_sub_one_eq_mod]
    unfold localIndex
    rfl
  rw [lc.ptr s x base]
  change bv x + (z <<< (5 : Nat)) = _
  rw [shift5,val];exact BitVec.ofNat_add_ofNat _ _

theorem shadow_off {code : List Instr} {h : BitVec 6} {m d : Nat} (lc : LocOff code h m d)
    {s : MachineState} {b : Nat} {fs : Fields} (room : Room b fs)
    (w : Streams (shadow s) b fs) : Streams (shadow (seq s code)) b fs := by
  let t := seq s code
  have c := w.cursor
  have e (r : Reg) (hr : Reg.x23 ≠ r) (k : t.getReg r = s.getReg r) :
      (shadow t).getReg r = (shadow s).getReg r := by
    rw [shadow_reg t hr,shadow_reg s hr]; exact k
  refine w.move room (fun z _ => congrFun (lc.mem s) z) ⟨(e .x15 (by decide) (lc.x15 s)).trans c.fast,
    (e .x22 (by decide) (lc.x22 s)).trans c.slow,
    ((shadow_x23 t).trans ((lc.x2 s).trans (shadow_x23 s).symm)).trans c.used⟩
    (e .x24 (by decide) (lc.x24 s))

/-- Two lower siblings written by the paired writers. -/
theorem low_pair (o : Oracle) (td : TD) (i : Index) {p xA nA y n dA mA mB L1 L2 : Nat}
    {hA hB : BitVec 6} {codeA codeB : List Instr}
    (lcA : LocOff codeA hA mA dA) (lA : codeA.length = L1)
    (lcB : LocOff codeB hB mB 0) (lB : codeB.length = L2)
    (locA : covers p codeA = true) (code1 : covers (p+L1) (fieldA 48) = true)
    (locB : covers (p+L1+17) codeB = true) (code2 : covers (p+L1+17+L2) (fieldB 48) = true)
    (bd : p+L1+17+L2+17 ≤ 4919)
    (loA : 2 ≤ hA.toNat) (hiA : hA.toNat ≤ 5) (wA : nA = 2^(6-hA.toNat)) (mA' : mA = nA-1)
    (loB : 2 ≤ hB.toNat) (hiB : hB.toNat ≤ 5) (wB : n = 2^(6-hB.toNat)) (mB' : mB = n-1)
    (hy : y = xA+dA) (alA : xA%8=0) (limA : xA+32*nA ≤ 8192) (al : y%8=0) (lim : y+32*n ≤ 8192) :
    Stage o td (fun s => Layer td o i y n s ∧ HeapRow td o s xA (groupBase i nA) nA)
      (Layer td o i y n) p (p+L1+17+L2+17) [sibling td o i hA.toNat, sibling td o i hB.toNat] := by
  intro s b fs pc pre stored stream room
  obtain ⟨layer,rowA⟩ := pre
  have w1 : levelWidth hA.toNat = 192+48 := by
    simp [levelWidth,hiA,show ¬ hA.toNat ≤ 1 by omega]
  have w2 : levelWidth hB.toNat = 192+48 := by
    simp [levelWidth,hiB,show ¬ hB.toNat ≤ 1 by omega]
  have top1 := local_top o td i loA hiA
  have top2 := local_top o td i loB hiB
  simp only [sibling,w1,w2,ite_eq_right (by omega : hA.toNat ≠ 0),
    ite_eq_right (by omega : hB.toNat ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  -- first locator
  let t := seq s codeA
  have st : Stable s t := lcA.stable s
  have ptr1 : t.getReg .x27 = bv (xA+32*localIndex i hA.toNat nA) :=
    off_ptr lcA i layer.pick.idx (by rw [layer.ready.base,hy]) hiA wA mA'
  obtain ⟨below1,eq1⟩ := local_address i (by omega) hiA wA
  have read1 : readBuffer t (xA+32*localIndex i hA.toNat nA) 32 =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^hA.toNat) ^^^ 1) := by
    rw [← eq1]
    exact (rowA.keep alA limA (fun z _ => congrFun (lcA.mem s) z)) _ below1
  have c := stream.cursor
  have ts : Streams t b fs :=
    stream.move room.left.left (fun z _ => congrFun (lcA.mem s) z)
      ⟨(lcA.x15 s).trans c.fast,(lcA.x22 s).trans c.slow,(lcA.x23 s).trans c.used⟩ (lcA.x24 s)
  refine (fixedStraight pc locA (lcA.ok s)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  rw [lA] at pt
  refine (emitA o pt code1 (by omega) (by decide) (by decide) (st.x11.trans layer.ready.bytes) ts room.left ptr1
    (by omega) (by unfold proofBase;omega) read1 top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  have sv' := st.trans sv
  have memv : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z :=
    fun z hz => (keep1 z hz).trans (congrFun (lcA.mem s) z)
  have layv : Layer td o i y n v := layer.move sv' al lim memv
  -- second locator
  let t2 := seq v codeB
  have st2 : Stable v t2 := lcB.stable v
  have ptr2 : t2.getReg .x27 = bv (y+32*localIndex i hB.toNat n) :=
    off_ptr lcB i layv.pick.idx (by rw [layv.ready.base,Nat.add_zero]) hiB wB mB'
  obtain ⟨below2,eq2⟩ := local_address i (by omega) hiB wB
  have read2 : readBuffer t2 (y+32*localIndex i hB.toNat n) 32 =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB.toNat) ^^^ 1) := by
    rw [← eq2]
    exact (layv.row.keep al lim (fun z _ => congrFun (lcB.mem v) z)) _ below2
  refine (fixedStraight pv locB (lcB.ok v)).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  rw [lB] at pt2
  apply (emitB o pt2 code2 (by omega) (by decide) (by decide) (st2.x11.trans layv.ready.bytes)
    (shadow_off lcB room.left wv) room ptr2
    (by omega) (by unfold proofBase;omega) read2 top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  have memz : ∀ q : Word, q.toNat < proofBase → z.mem q = v.mem q :=
    fun q hq => (keep2 q hq).trans (congrFun (lcB.mem v) q)
  refine ⟨pz,layv.move (st2.trans sz) al lim memz,
    ⟨sv'.rest.trans (st2.trans sz).rest,fun q lo hi => (memz q hi).trans (memv q hi)⟩,wz⟩

theorem rows_stage (o : Oracle) (td : TD) (i : Index) {p x y n : Nat}
    (prep : covers p prepJ = true) (rows : covers (p+2) (rowsU 64 1 n) = true)
    (size : n+1 ≤ 16) (nlo : 2 ≤ n+1) (al : x%8=0) (adj : x+64*(n+1)=y) (lim : y+32*(n+1) ≤ 8192) :
    Stage o td (Layer td o i x (2*(n+1))) (Layer td o i y (n+1)) p (p+4*n+5) [] :=
  Stage.join (l := []) (prepare_stage o td i (p := p) (x := x) (y := y) (n := n+1) prep size nlo al adj (by omega))
    (build_stage o td i (p := p+2) (n := n) (y := y) (d := 64) (e := 1) (z := p+4*n+5)
      (by decide) (by decide) (by decide) (by decide) rows (by ring) (by omega) lim)

theorem height23 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 2048 32) (Layer td o i 3584 8) 3080 3220 [sibling td o i 2, sibling td o i 3] :=
  Stage.join (l := []) (rows_stage o td i (p := 3080) (n := 15) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide))
  (Stage.join (l := []) (rows_keep o td i (p := 3145) (n := 7) (x := 3072) (y := 3584) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide))
  (low_pair o td i (p := 3178) (xA := 3072) (nA := 16) (hA := 2) (hB := 3) offA2 rfl offB3 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)))

theorem height45 (o : Oracle) (td : TD) (i : Index) :
    Stage o td (Layer td o i 3584 8) (Layer td o i 3968 2) 3220 3287 [sibling td o i 4, sibling td o i 5] :=
  Stage.join (l := []) (rows_stage o td i (p := 3220) (n := 3) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide))
  (Stage.join (l := []) (rows_keep o td i (p := 3237) (n := 1) (x := 3840) (y := 3968) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide))
  (low_pair o td i (p := 3246) (xA := 3840) (nA := 4) (hA := 4) (hB := 5) offA4 rfl offB5 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)))

end C20B
