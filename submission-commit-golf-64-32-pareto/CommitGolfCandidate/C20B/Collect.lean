import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C19B.OpenPack

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

/-- The fast stream has reached `gs`; the carry and slow stream still belong to `fs`. -/
structure Pending (lag : Nat) (s : MachineState) (b : Nat) (fs gs : Fields) : Prop where
  fast : Written s proofBase (fastBits gs)
  slow : Written s b (slowBits fs)
  carry : WordBits (s.getReg .x24) (remainder (slowBits fs))
  cursor : Cursor (fastEnd gs - lag) (slowEnd b fs) (fill fs) s

theorem collect_values {s : MachineState} {y : Nat} {r : Reg} (hr : Collector r)
    (dst : s.getReg .x12 = bv y) :
    let t := seq s (collect r)
    t.mem = (storeFast s y y).mem ∧ t.getReg r = s.getMem (bv (y+16)) ∧
      t.getReg .x24 = s.getReg .x24 ∧ ∀ q, Collector q → q ≠ r → t.getReg q = s.getReg q := by
  have a16 : bv y + signExtend12 16 = bv (y+16) := BitVec.ofNat_add_ofNat y 16
  have a24 : bv y + signExtend12 24 = bv (y+24) := BitVec.ofNat_add_ofNat y 24
  rw [storeFast_self]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rcases hr with rfl|rfl|rfl|rfl <;> simp (disch := decide) only [seq,collect,List.foldl_cons,List.foldl_nil,
      execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,dst,a16,a24] <;> rfl
  · rcases hr with rfl|rfl|rfl|rfl <;> simp (disch := decide) only [seq,collect,List.foldl_cons,List.foldl_nil,
      execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,dst,a16]
  · rcases hr with rfl|rfl|rfl|rfl <;> rfl
  · rintro q (rfl|rfl|rfl|rfl) ne <;> rcases hr with rfl|rfl|rfl|rfl <;> first | rfl | contradiction

theorem bits48 {s : MachineState} {y : Nat} {d : Digest} (al : y%8=0) (read : readBuffer s y 32 = d)
    (top : (GradedParent.C2.T.swapW23 d).toNat < 2^(192+48)) :
    WordBits (s.getMem (bv (y+16))) (restPart (192+48) d) := by
  have fit := top_fit (r := 48) (by decide) (by decide) al read top
  have value : d.extractLsb' 128 64 = s.getMem (bv (y+16)) := by
    rw [← read]; exact read_digest_word s y 2 al (by decide)
  rw [reference_remainder _ _ (by decide),value]
  intro j hj
  conv_lhs => rw [← fit, mask_remainder_bits _ _ _ (by decide) (by decide)]
  by_cases lt : j < 48 <;> simp [List.getD_eq_getElem?_getD,lt]

theorem collect_field {s t : MachineState} {lag b : Nat} {fs gs : Fields} {v : Digest} {r : Reg}
    (hr : Collector r) (h : Pending lag s b fs gs) (rr : RowResult (seq s (slotA lag)) t (fastEnd gs) v)
    (dst : t.getReg .x12 = bv (fastEnd gs)) (room : Room b gs) (old : Room b fs)
    (extra : fastEnd gs + 32 ≤ b) (top : (GradedParent.C2.T.swapW23 v).toNat < 2^(192+48)) :
    let z := seq t (collect r)
    Keep s z ∧ (∀ x : Word, x.toNat < proofBase → z.mem x = s.mem x) ∧
    Pending (lag+24) z b fs (gs++[(192+48,v)]) ∧ WordBits (z.getReg r) (restPart (192+48) v) ∧
    ∀ q, Collector q → q ≠ r → z.getReg q = s.getReg q := by
  have win := room.fast
  have lo := win.1
  have hi : fastEnd gs+24 < 2^64 := by have := win.2.1; omega
  have cur := h.cursor
  have ct : Cursor (fastEnd gs-lag) (slowEnd b fs) (fill fs) t :=
    ⟨(rr.2.1 _).trans cur.fast,(rr.2.1 _).trans cur.slow,(rr.2.1 _).trans cur.used⟩
  obtain ⟨st,cz⟩ := collect_stable hr dst win ct
  obtain ⟨mem,val,carry,regs⟩ := collect_values hr dst
  let z := seq t (collect r)
  have eq (x : Nat) : wordAt z x = wordAt (storeFast t (fastEnd gs) (fastEnd gs)) x := congrFun mem (bv x)
  have far (x : Nat) (bound : x < 2^64) (dist : x < fastEnd gs ∨ fastEnd gs+32 ≤ x) :
      wordAt z x = wordAt s x := by
    rw [eq,fast_frame _ _ _ _ hi bound (by omega)]
    apply rr.2.2 (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];exact dist
  have prior := h.fast.move (t := z) (fun x _ hx => far x (by change x < fastEnd gs at hx;omega) (Or.inl hx))
  refine ⟨(keep_slotA s lag).trans ((rr.keepR lo).trans st.keepR),?_,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    have k := far x.toNat (BitVec.isLt _) (Or.inl (lt_of_lt_of_le hx lo))
    simp only [wordAt,BitVec.ofNat_toNat,BitVec.setWidth_eq] at k; exact k
  · rw [show fastBits (gs ++ [(192+48,v)]) = fastBits gs ++ wordPart (192+48) v by simp [fastBits]]
    apply fast_extend prior
    intro k hk
    have small : k < 3 := by omega
    rw [eq,fast_copy _ _ _ _ hi small,encodeVal,ite_eq_left (show 192 ≤ 192+48 ∧ 192+48 < 256 by decide),
      swapW23_word _ k small,← rr.1]
    interval_cases k
    · exact (read_digest_word t _ 0 win.2.2 (by decide)).symm
    · exact (read_digest_word t _ 1 win.2.2 (by decide)).symm
    · exact (read_digest_word t _ 3 win.2.2 (by decide)).symm
  · apply h.slow.move
    intro x low high
    apply far _ _ (Or.inr (by omega))
    have := old.hi;unfold slowEnd at *;omega
  · rw [carry,rr.2.1];exact h.carry
  · rw [fastEnd_append,show 8*widths (· / 64) [(192+48,v)] = 24 by norm_num [widths],Nat.add_sub_add_right]
    exact cz
  · rw [val]; exact bits48 win.2.2 rr.1 top
  · intro q qh ne
    rw [regs q qh ne,rr.2.1]
    rcases qh with rfl|rfl|rfl|rfl <;> rfl

theorem collect_root (o : Oracle) (td : TD) (i : Index) {p lag w h : Nat} {r : Reg} {l : List (Nat × Nat × Nat)}
    (hr : Collector r) (c1 : covers p (slotA lag) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22)) (c2 : covers (p+3) (collect r) = true)
    (ds : lag < 2048) (lo : 2 ≤ h) (hi : h ≤ 5)
    (hj : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 ∧ ((LENGTH+i.val)/2^h) ^^^ 1 < LENGTH/2)
    {s : MachineState} {b : Nat} {fs gs : Fields} (pc : At p s)
    (pre : PreRoot td o i w l (((LENGTH+i.val)/2^h) ^^^ 1) s)
    (stream : Pending lag s b fs gs) (room : Room b gs) (old : Room b fs) (extra : fastEnd gs+32 ≤ b) :
    Reaches o s (fun t => At (p+6) t ∧ Lowered td o i w l t ∧ Frame s t ∧
      Pending (lag+24) t b fs (gs ++ [sibling td o i h]) ∧
      WordBits (t.getReg r) (restPart (sibling td o i h).1 (sibling td o i h).2) ∧
      ∀ q, Collector q → q ≠ r → t.getReg q = s.getReg q) := by
  obtain ⟨L,x,hx,row,xa,xb⟩ := pre
  have aw := room.fast
  have back : fastEnd gs - lag + lag = fastEnd gs := Nat.sub_add_cancel (by have := aw.1;omega)
  have ok : linearOK s (slotA lag) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,↓reduceIte,pcSet];simp
  refine (fixedStraight pc c1 ok).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have y12 : (seq s (slotA lag)).getReg .x12 = bv (fastEnd gs) := by
    have v := slot_value (d := lag) stream.cursor.fast ds
    rw [back] at v;exact v
  have inp : RootIn x (seq s (slotA lag)) := ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩
  refine (root_node o td (p := p+1) pt op tr inp y12 aw.2.2 aw.2.1 hj.1 hj.2
    (by have r0 := row 0 (by norm_num);simp at r0;exact r0) (by have r1 := row 1 (by norm_num);simp at r1;exact r1)).reaches.bind ?_
  rintro t ⟨pt',rr⟩
  have dst : t.getReg .x12 = bv (fastEnd gs) := (rr.2.1 _).trans y12
  apply (fixedStraight pt' c2 (collect_ok hr dst aw)).reaches.imp
  rintro _ ⟨pv,rfl⟩
  obtain ⟨keep,mem,pend,bits,q⟩ := collect_field hr stream rr dst room old extra (local_top o td i lo hi)
  rw [sibling_root td o i lo hi]
  exact ⟨pv,L.move keep mem,⟨keep.save.rest,fun z _ hz => mem z hz⟩,pend,bits,q⟩

theorem select_root (o : Oracle) (td : TD) (i : Index) {p lag c j w : Nat} {l : List (Nat × Nat × Nat)}
    (cov : covers p (setX c) = true) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (m : (2048+c,2*j,2) ∈ l) {s : MachineState} {b : Nat} {fs gs : Fields}
    (pc : At p s) (pre : Lowered td o i w l s) (h : Pending lag s b fs gs) :
    Reaches o s (fun t => At (p+1) t ∧ PreRoot td o i w l j t ∧ Frame s t ∧ Pending lag t b fs gs ∧
      ∀ q, Collector q → t.getReg q = s.getReg q) := by
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,↓reduceIte,pcSet];simp
  have st : Stable s (seq s (setX c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have x10 : (seq s (setX c)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [pre.low.base,smallOff cl];exact BitVec.ofNat_add_ofNat _ _
  have L := pre.move st.keepR (fun _ _ => rfl)
  obtain ⟨row,_,_⟩ := L.rows _ m
  have cur := h.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨L,_,x10,row,by omega,cb⟩,⟨st.rest,fun _ _ _ => rfl⟩,
    ⟨h.fast,h.slow,h.carry,cur.fast,cur.slow,cur.used⟩,?_⟩
  rintro _ (rfl|rfl|rfl|rfl) <;> rfl

end C20B
