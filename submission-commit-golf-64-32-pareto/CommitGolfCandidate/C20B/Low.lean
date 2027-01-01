import CommitGolfCandidate.C20B.Scratch
import CommitGolfCandidate.C20B.EmitK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048


/-! The level-one node above the opened leaf is skipped: the indirect jump at word 3063
selects the variant that hashes the other fifteen pairs, the height-one sibling straight into
the record. `Holed` records what the sibling subtrees need: every level-one row outside the
pair above the opened leaf. -/
structure Holed (td : TD) (o : Oracle) (i : Index) (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready 0 1536 s
  row : ∀ k, k < 16 → k/2 ≠ i.val/2%16/2 →
    readBuffer s (1024+32*k) 32 = nodes (sparse td) o.compression (groupBase i 16 + k)

theorem Holed.move {td : TD} {o : Oracle} {i : Index} {s v : MachineState}
    (h : Holed td o i s) (st : Stable s v)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : Holed td o i v := by
  have m : Away s v proofBase (2^64) := by
    intro z hz
    apply keep z
    have := z.isLt
    omega
  refine ⟨h.pick.stable st,h.ready.saved st.save (st.x12.trans h.ready.dst),?_⟩
  intro k hk ne
  rw [m.digest (x := 1024+32*k) (by omega) (by omega) (Or.inl (by unfold proofBase; omega))]
  exact h.row k hk ne

theorem Holed.at {td : TD} {o : Oracle} {i : Index} {s : MachineState} (H : Holed td o i s)
    (k : Nat) (hk : k < 16) (ne : k/2 ≠ i.val/2%16/2) {a b : Nat} (ea : a = 1024+32*k)
    (eb : b = groupBase i 16 + k) :
    readBuffer s a 32 = nodes (sparse td) o.compression b := by
  subst ea eb; exact H.row k hk ne

theorem HeapRow.at {td : TD} {o : Oracle} {s : MachineState} {y j n : Nat}
    (h : HeapRow td o s y j n) (k : Nat) (hk : k < n) {a b : Nat} (ea : a = y+32*k)
    (eb : b = j+k) : readBuffer s a 32 = nodes (sparse td) o.compression b := by
  subst ea eb; exact h k hk

theorem xor_one_cases (a : Nat) : (a%2 = 0 ∧ a ^^^ 1 = a+1) ∨ (a%2 = 1 ∧ a ^^^ 1 = a-1) := by
  rcases Nat.even_or_odd a with h|h
  · exact Or.inl ⟨Nat.even_iff.mp h,Nat.xor_one_of_even h⟩
  · exact Or.inr ⟨Nat.odd_iff.mp h,Nat.xor_one_of_odd h⟩

/-- The level-one rows under the sibling at height `h` do not contain the skipped row. -/
theorem Holed.sub {td : TD} {o : Oracle} {i : Index} {s : MachineState} (H : Holed td o i s)
    {h nn C K : Nat} (lo : 2 ≤ h) (hi : h ≤ 4) (width : nn = 2^(5-h)) (KC : K = 64*C)
    (Cn : C*nn = 8) :
    HeapRow td o s (1024+K*localIndex i h nn) (2*(C*(((LENGTH+i.val)/2^h) ^^^ 1))) (2*C) := by
  obtain ⟨below,eq⟩ := local_address i (by omega) hi width
  rw [← eq]
  have px := xor_one_cases (i.val/2^h % nn)
  unfold localIndex at below ⊢
  generalize (i.val/2^h % nn) ^^^ 1 = Lx at below px ⊢
  intro m hm
  have lt : i.val < 16777216 := i.isLt
  interval_cases h
  · simp only [Nat.reducePow,Nat.reduceSub] at width px
    subst width
    obtain rfl : C = 1 := by omega
    subst KC
    exact H.at (2*Lx+m) (by omega) (by omega) (by omega) (by unfold groupBase; omega)
  · simp only [Nat.reducePow,Nat.reduceSub] at width px
    subst width
    obtain rfl : C = 2 := by omega
    subst KC
    exact H.at (4*Lx+m) (by omega) (by omega) (by omega) (by unfold groupBase; omega)
  · simp only [Nat.reducePow,Nat.reduceSub] at width px
    subst width
    obtain rfl : C = 4 := by omega
    subst KC
    exact H.at (8*Lx+m) (by omega) (by omega) (by omega) (by unfold groupBase; omega)

theorem same_digest {s t : MachineState} (h : t.mem = s.mem) {x : Nat} (al : x%8=0)
    (hi : x+32 ≤ 68719476736) : readBuffer t x 32 = readBuffer s x 32 :=
  (show Away s t 0 0 from fun w _ => congrFun h w).digest al hi (Or.inr (by omega))

theorem Inputs.same {td : TD} {o : Oracle} {s v : MachineState} {x y d j n e : Nat}
    (h : Inputs td o s x y d j n e) (mem : v.mem = s.mem) : Inputs td o v x y d j n e := by
  intro i hi
  obtain ⟨al,lim,sep,lo,lt,cut,left,right⟩ := h i hi
  exact ⟨al,lim,sep,lo,lt,cut,(same_digest mem al (by omega)).trans left,
    (same_digest mem (by omega) (by omega)).trans right⟩

theorem Inputs.head {td : TD} {o : Oracle} {s : MachineState} {x j : Nat}
    (h : Inputs td o s x 1024 416 j 16 0) (m : Nat) (le : m ≤ 16) :
    Inputs td o s x 1024 416 j m 0 := by
  intro i hi
  obtain ⟨al,lim,sep,lo,lt,cut,left,right⟩ := h i (by omega)
  exact ⟨al,lim,by omega,lo,lt,cut,left,right⟩

/-- Later rows of the level-one layer, after earlier rows were written. -/
theorem Inputs.part {td : TD} {o : Oracle} {s v : MachineState} {x j : Nat}
    (h : Inputs td o s x 1024 416 j 16 0) (aw : Away s v 1024 512) (a m : Nat) (le : a+m ≤ 16) :
    Inputs td o v (x+416*a) (1024+32*a) 416 (j+a) m 0 := by
  intro i hi
  obtain ⟨al,lim,sep,lo,lt,cut,left,right⟩ := h (a+i) (by omega)
  dsimp only
  rw [show x+416*a+416*i = x+416*(a+i) by omega,show j+a+i = j+(a+i) by omega]
  refine ⟨al,lim,by omega,lo,lt,cut,?_,?_⟩
  · exact (aw.digest al (by omega) (by omega)).trans left
  · rw [aw.digest (x := x+416*(a+i)+32) (by omega) (by omega) (by omega),right]

theorem compression_inputP {s : MachineState} {x y : Nat} (src : s.getReg .x10 = bv x)
    (bytes : s.getReg .x11 = 64) (dst : s.getReg .x12 = bv y) (kind : s.getReg .x13 = 0)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y+40 ≤ 68719476736) :
    oracleInput s = some (.inl (readBuffer s (x+32) 32 ++ readBuffer s x 32)) := by
  have a : (s.getReg .x10).toNat = x := by
    rw [src,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have b : (s.getReg .x12).toNat = y := by
    rw [dst,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have c : (s.getReg .x11).toNat = 64 := by rw [bytes];rfl
  have d : (s.getReg .x13).toNat = 0 := by rw [kind];rfl
  have out : y+32 ≤ 68719476736 := by omega
  rw [← read_compression_halves s x xa]
  simp [oracleInput,d,c,a,b,xa,ya,rangeValid,MEMORY_BYTES,
    COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,xb,out]
  erw [ite_eq_left d]
  exact BitVec.setWidth_eq _

theorem write_rowP (s : MachineState) (y : Nat) (ya : y%8=0) (yb : y+40 ≤ 68719476736) (d : Digest) :
    RowResult s (writeBits s (bv y) d) y d := by
  refine ⟨?_, writeBits_register s _ d, ?_⟩
  · have h := write_bits_digest s y 0 d (by decide) (by decide)
    simpa using h
  intro q sep
  apply writeBits_memory_outside
  intro k hk eq
  rw [eq,align_toNat,BitVec.toNat_add,bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : y < 2^64),Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : y+k < 2^64)] at sep
  omega

/-- The streams survive a root written at or after the fast end and before the slow base. -/
theorem RowResult.streams {lag : Nat} {s t : MachineState} {b : Nat} {fs : Fields} {d : Digest}
    (h : StreamsL lag s b fs) (r : RowResult s t (fastEnd fs) d) (room : Room b fs)
    (extra : fastEnd fs + 32 ≤ b) : StreamsL lag t b fs := by
  have eq (x : Nat) (far : x < fastEnd fs ∨ fastEnd fs + 32 ≤ x) (hi : x < 68719476736) :
      wordAt t x = wordAt s x := by
    apply r.2.2 (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64)]; exact far
  have c := h.cursor
  refine ⟨h.fast.move ?_,h.slow.move ?_,(r.2.1 _).symm ▸ h.carry,
    ⟨(r.2.1 _).trans c.fast,(r.2.1 _).trans c.slow,(r.2.1 _).trans c.used⟩⟩
  · intro x _ hi
    exact eq _ (Or.inl hi) (by have := room.fast.2.1; unfold fastEnd at *;omega)
  · intro x lo hi
    have l := room.hi
    exact eq _ (Or.inr (by omega)) (by unfold slowEnd at l;omega)

/-- Sources far from a written range keep their inputs. -/
theorem Inputs.away {td : TD} {o : Oracle} {s v : MachineState} {x j A N : Nat}
    (h : Inputs td o s x 1024 416 j 16 0) (aw : Away s v A N)
    (sep : ∀ i, i < 16 → x+416*i+64 ≤ A) : Inputs td o v x 1024 416 j 16 0 := by
  intro i hi
  obtain ⟨al,lim,sp,lo,lt,cut,left,right⟩ := h i hi
  have f := sep i hi
  exact ⟨al,lim,sp,lo,lt,cut,(aw.digest al (by omega) (Or.inl (by omega))).trans left,
    (aw.digest (x := x+416*i+32) (by omega) (by omega) (Or.inl (by omega))).trans right⟩

/-- The compression of one input row is its heap node. -/
theorem Inputs.node {td : TD} {o : Oracle} {s : MachineState} {x j : Nat}
    (h : Inputs td o s x 1024 416 j 16 0) (i : Nat) (hi : i < 16) :
    combine o.compression (readBuffer s (x+416*i) 32) (readBuffer s (x+416*i+32) 32) =
      nodes (sparse td) o.compression (j+i) := by
  obtain ⟨al,lim,sp,lo,lt,cut,left,right⟩ := h i hi
  rw [left,right,rebuild_node o td (j+i) lo lt,← cut]
  rfl

/-- A compression with any aligned source whose output lands in the proof area. -/
theorem compress_cutS (o : Oracle) {s : MachineState} {p x y : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (tag : s.getReg .x5 = 0)
    (src : s.getReg .x10 = bv x) (bytes : s.getReg .x11 = 64) (dst : s.getReg .x12 = bv y)
    (kind : s.getReg .x13 = 0) (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736)
    (yb : y+40 ≤ 68719476736) :
    FixedCut o s 1 8 1 (fun t => At (p+1) t ∧ RowResult s t y
      (combine o.compression (readBuffer s x 32) (readBuffer s (x+32) 32))) := by
  have bound : p < 22080 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op tag
    (compression_inputP src bytes dst kind xa ya xb yb)).imp
  rintro _ rfl
  rw [dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

/-- The height-one sibling: its row is compressed straight into the record, which emits the
field; then the next source row and scratch destination are loaded. -/
theorem sib_emit (o : Oracle) {s : MachineState} {p x y n d d' c b : Nat} {fs : Fields}
    {v : Digest} (pc : At p s) (c1 : covers p (sibJ d) = true)
    (op : atWord (p+2) = some .ECALL) (c2 : covers (p+3) (gapJ d' c) = true)
    (hd : d < 2048) (hd' : d' < 2048) (hc : c < 2048) (row : Row x y n s)
    (stream : StreamsL 48 s b fs) (room : Room b (fs++[(8*32,v)]))
    (xa : (x+d)%8=0) (xb : x+d+64 ≤ 68719476736)
    (val : combine o.compression (readBuffer s (x+d) 32) (readBuffer s (x+d+32) 32) = v) :
    Reaches o s (fun t => At (p+5) t ∧ Save s t ∧ Row (x+d+d') c n t ∧
      Away s t (fastEnd fs) 32 ∧ StreamsL 80 t b (fs++[(8*32,v)])) := by
  have cur := stream.cursor
  have aw := room.left.fast
  have low := aw.1
  have hi36 := aw.2.1
  have back : fastEnd fs - 48 + 48 = fastEnd fs := Nat.sub_add_cancel (by omega)
  have fa : fastEnd (fs++[(8*32,v)]) = fastEnd fs + 32 := by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have extra : fastEnd fs + 32 ≤ b := by have h := room.fits; rw [fa] at h; exact h
  have ok1 : linearOK s (sibJ d) := by
    simp only [sibJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [row.source,smallOff hd]; exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (fastEnd fs) := by
    have e : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (fastEnd fs - 48 + 48) := by
      rw [cur.fast,smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
    rw [back] at e; exact e
  refine (fixedStraight (o := o) pc c1 ok1).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have pt' : At (p+2) (seq s (sibJ d)) := by simpa [sibJ] using pt
  have e10 : (seq s (sibJ d)).getReg .x10 = bv (x+d) := sx
  have e12 : (seq s (sibJ d)).getReg .x12 = bv (fastEnd fs) := sy
  have m5 : (seq s (sibJ d)).getReg .x5 = 0 := row.tag
  have m11 : (seq s (sibJ d)).getReg .x11 = 64 := row.bytes
  have m13 : (seq s (sibJ d)).getReg .x13 = 0 := row.kind
  have m6 : (seq s (sibJ d)).getReg .x6 = bv n := row.count
  have mm : (seq s (sibJ d)).mem = s.mem := rfl
  have val' : combine o.compression (readBuffer (seq s (sibJ d)) (x+d) 32)
      (readBuffer (seq s (sibJ d)) (x+d+32) 32) = v := by
    rw [same_digest mm xa (by omega),same_digest mm (by omega) (by omega)]; exact val
  refine (compress_cutS o (x := x+d) (y := fastEnd fs) pt' op m5 e10 m11 e12 m13 xa aw.2.2 xb
    aw.2.1).reaches.bind ?_
  rintro t ⟨pt2,rr⟩
  have h1 : StreamsL 48 (seq s (sibJ d)) b fs :=
    ⟨stream.fast,stream.slow,stream.carry,⟨cur.fast,cur.slow,cur.used⟩⟩
  have h2 : StreamsL 48 t b fs := RowResult.streams h1 rr room.left extra
  have c2' := h2.cursor
  have pt3 : At (p+3) t := pt2
  have ok2 : linearOK t (gapJ d' c) := by
    simp only [gapJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight (o := o) pt3 c2 ok2).reaches.imp ?_
  rintro _ ⟨pw,rfl⟩
  have r10 : t.getReg .x10 = bv (x+d) := (rr.2.1 _).trans e10
  have f10 : t.getReg .x10 + signExtend12 (BitVec.ofNat 12 d') = bv (x+d+d') := by
    rw [r10,smallOff hd']; exact BitVec.ofNat_add_ofNat _ _
  have f12 : t.getReg .x0 + signExtend12 (BitVec.ofNat 12 c) = bv c := by
    rw [smallOff hc,show t.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  have sv1 : Save s (seq s (sibJ d)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have sr : SameRegs (seq s (sibJ d)) t := ⟨fun z _ hi => rr.2.2 z (Or.inl (by omega)),rr.2.1⟩
  have sv3 : Save t (seq t (gapJ d' c)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have away : Away s (seq t (gapJ d' c)) (fastEnd fs) 32 := fun z hz => rr.2.2 z hz
  have h3 : StreamsL 48 (seq t (gapJ d' c)) b fs :=
    ⟨h2.fast,h2.slow,h2.carry,⟨c2'.fast,c2'.slow,c2'.used⟩⟩
  have mt : (seq t (gapJ d' c)).mem = t.mem := rfl
  have read : readBuffer (seq t (gapJ d' c)) (fastEnd fs) 32 = v :=
    (same_digest mt aw.2.2 (by omega)).trans (rr.1.trans val')
  have cp : Copied (fastEnd fs - 48) (seq t (gapJ d' c)) (seq t (gapJ d' c)) (fastEnd fs)
      (slowEnd b fs) (fill fs) (fastEnd fs) 32 :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,
      h3.cursor,fun _ _ => rfl,fun _ _ => rfl⟩
  have hfin : StreamsL 80 (seq t (gapJ d' c)) b (fs++[(8*32,v)]) := by
    apply cp.streams h3 (by omega) (by decide) room
    intro k hk
    rw [← read]
    exact (read_digest_word _ _ _ aw.2.2 (by omega)).symm
  exact ⟨by simpa [gapJ] using pw,(sv1.trans sr.stable.save).trans sv3,
    ⟨(rr.2.1 _).trans m5,f10,(rr.2.1 _).trans m11,f12,(rr.2.1 _).trans m13,(rr.2.1 _).trans m6⟩,
    away,hfin⟩

theorem hop_cut (o : Oracle) {s : MachineState} {p a b x y c e f u : Nat} (pc : At p s)
    (cov : covers p (hopJ a b) = true) (ha : a < 2048) (hb : b < 2048)
    (row : Row x y c s) (cur : Cursor e f u s) :
    Reaches o s (fun v => At (p+2) v ∧ Save s v ∧ Row (x+a) (y+b) c v ∧ Cursor e f u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.mem = s.mem) := by
  have ok : linearOK s (hopJ a b) := by
    simp only [hopJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 a) = bv (x+a) := by
    rw [row.source,smallOff ha]; exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x12 + signExtend12 (BitVec.ofNat 12 b) = bv (y+b) := by
    rw [row.dst,smallOff hb]; exact BitVec.ofNat_add_ofNat _ _
  apply (fixedStraight (o := o) pc cov ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨row.tag,sx,row.bytes,sy,row.kind,row.count⟩,⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl⟩

theorem run_cut (o : Oracle) (td : TD) {p n x y c a b u j : Nat} {s : MachineState}
    (cov : covers p (rowsU 416 0 n) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y 416 j (n+1) 0) :
    Reaches o s (fun v => At (p+(3*n+2)) v ∧ Save s v ∧
      Row (x+416*n) (y+32*(n+1)) (v.getReg .x6).toNat v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧ HeapRow td o v y j (n+1)) := by
  apply (rebuild_rowsU o td (e := 0) (d := 416) (by decide) (by decide) (by decide) (by decide)
    n cov pc cur row ya yb ins).reaches.imp
  rintro v ⟨pv,sv,dv,cv,cc,keep,out,xv,-⟩
  exact ⟨by rw [show p+(3*n+2) = p+(3+0)*n+(2+0) by omega]; exact pv,sv,
    row_any _ _ (sv.rest.x5.trans row.tag) xv (sv.x11.trans row.bytes) dv (sv.x13.trans row.kind),
    cv,cc,keep,out⟩

theorem key_cut (o : Oracle) {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (keyJ q) = true) (cur : Cursor a b u s) :
    Reaches o s (fun v => At (p+1) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.mem = s.mem ∧
      v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have ok : linearOK s (keyJ q) := by
    simp only [keyJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (fixedStraight (o := o) pc cov ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl,key_value s q hq⟩

theorem pad_cut (o : Oracle) {s : MachineState} {p q a b u : Nat} (hq : q < 16) (pc : At p s)
    (cov : covers p (padJ q) = true) (cur : Cursor a b u s) :
    Reaches o s (fun v => At (p+2) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.mem = s.mem ∧
      v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have ok : linearOK s (padJ q) := by
    simp only [padJ,keyJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (fixedStraight (o := o) pc cov ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl,key_value _ q hq⟩

/-- Value side of one variant: every level-one row outside the pair of `q` holds its heap
node, and the sibling's node is the new record field. -/
theorem variant_cut (o : Oracle) (td : TD) {s : MachineState} {q x c b j : Nat} {fs : Fields}
    {v : Digest} (hq : q < 16) (pc : At (variantAt q) s) (stream : StreamsL 48 s b fs)
    (room : Room b (fs++[(8*32,v)])) (row : Row x 1024 c s)
    (ins : Inputs td o s x 1024 416 j 16 0) (far : x+416*16 ≤ fastEnd fs)
    (val : nodes (sparse td) o.compression (j+(q ^^^ 1)) = v) :
    Reaches o s (fun t => At (variantAt q + 47) t ∧ Save s t ∧ t.getReg .x12 = bv 1536 ∧
      StreamsL 80 t b (fs++[(8*32,v)]) ∧
      (∀ z : Word, (z.toNat < 1024 ∨ 1536 ≤ z.toNat) → z.toNat < proofBase → t.mem z = s.mem z) ∧
      (∀ k, k < 16 → k/2 ≠ q/2 →
        readBuffer t (1024+32*k) 32 = nodes (sparse td) o.compression (j+k)) ∧
      t.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have cur := stream.cursor
  have aw := room.left.fast
  have low := aw.1
  have hi36 := aw.2.1
  have al0 : x%8=0 := by have h := (ins 0 (by decide)).1; omega
  rcases (show q = 0 ∨ q = 1 ∨ q = 14 ∨ q = 15 ∨ (2 ≤ q ∧ q < 14) by omega) with
    rfl|rfl|rfl|rfl|⟨lo,hi⟩
  · have c1 : covers 21888 (sibJ 416) = true := sib_code 0 (by decide)
    have op : atWord (21888+2) = some .ECALL := sib_op 0 (by decide)
    have c2 : covers (21888+3) (gapJ 416 1088) = true := gap_code 0 (by decide)
    have c3 : covers 21893 (rowsU 416 0 13) = true := b_code 0 (by decide)
    have c4 : covers 21934 (keyJ 0) = true := tail_code 0 (by decide)
    have pc0 : At 21888 s := pc
    have sv : combine o.compression (readBuffer s (x+416) 32) (readBuffer s (x+416+32) 32) = v := by
      have h := ins.node 1 (by decide)
      rw [show x+416*1 = x+416 by omega] at h
      exact h.trans val
    refine (sib_emit o pc0 c1 op c2 (by decide) (by decide) (by decide) row stream room (by omega)
      (by omega) sv).bind ?_
    rintro t ⟨pt,st,rt,awt,ht⟩
    have insT : Inputs td o t x 1024 416 j 16 0 := ins.away awt (fun i hi => by omega)
    have rt' : Row (x+416*2) (1024+32*2) c t := by
      have h := rt
      rwa [show x+416+416 = x+416*2 by omega] at h
    refine (run_cut o td (n := 13) c3 pt ht.cursor rt' (by decide) (by decide)
      (insT.part (fun _ _ => rfl) 2 (13+1) (by decide))).bind ?_
    rintro w ⟨pw,sw,rw',cw,ccW,keep,out⟩
    apply (key_cut o (q := 0) hq (p := 21934) pw c4 cw).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(st.trans sw).trans sz.save,sz.x12.trans rw'.dst,?_,?_,?_,kz⟩
    · exact ht.move room (fun y lo => by
        rw [congrFun mz y]; exact keep y (Or.inr (by unfold proofBase at lo; omega))) cz
        (ccZ.trans ccW)
    · intro y hy hp
      rw [congrFun mz y,keep y (by omega)]
      exact awt y (Or.inl (by unfold proofBase at hp; omega))
    · intro k hk ne
      exact (same_digest mz (by omega) (by omega)).trans
        (out.at (k-2) (by omega) (by omega) (by omega))
  · have c1 : covers 21760 (sibJ 0) = true := sib_code 1 (by decide)
    have op : atWord (21760+2) = some .ECALL := sib_op 1 (by decide)
    have c2 : covers (21760+3) (gapJ 832 1088) = true := gap_code 1 (by decide)
    have c3 : covers 21765 (rowsU 416 0 13) = true := b_code 1 (by decide)
    have c4 : covers 21806 (keyJ 1) = true := tail_code 1 (by decide)
    have pc0 : At 21760 s := pc
    have sv : combine o.compression (readBuffer s (x+0) 32) (readBuffer s (x+0+32) 32) = v := by
      have h := ins.node 0 (by decide)
      rw [show x+416*0 = x+0 by omega] at h
      exact h.trans val
    refine (sib_emit o pc0 c1 op c2 (by decide) (by decide) (by decide) row stream room (by omega)
      (by omega) sv).bind ?_
    rintro t ⟨pt,st,rt,awt,ht⟩
    have insT : Inputs td o t x 1024 416 j 16 0 := ins.away awt (fun i hi => by omega)
    have rt' : Row (x+416*2) (1024+32*2) c t := by
      have h := rt
      rwa [show x+0+832 = x+416*2 by omega] at h
    refine (run_cut o td (n := 13) c3 pt ht.cursor rt' (by decide) (by decide)
      (insT.part (fun _ _ => rfl) 2 (13+1) (by decide))).bind ?_
    rintro w ⟨pw,sw,rw',cw,ccW,keep,out⟩
    apply (key_cut o (q := 1) hq (p := 21806) pw c4 cw).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(st.trans sw).trans sz.save,sz.x12.trans rw'.dst,?_,?_,?_,kz⟩
    · exact ht.move room (fun y lo => by
        rw [congrFun mz y]; exact keep y (Or.inr (by unfold proofBase at lo; omega))) cz
        (ccZ.trans ccW)
    · intro y hy hp
      rw [congrFun mz y,keep y (by omega)]
      exact awt y (Or.inl (by unfold proofBase at hp; omega))
    · intro k hk ne
      exact (same_digest mz (by omega) (by omega)).trans
        (out.at (k-2) (by omega) (by omega) (by omega))
  · have c0 : covers 20096 (rowsU 416 0 13) = true := a_code 14 (by decide)
    have c1 : covers 20137 (sibJ 832) = true := sib_code 14 (by decide)
    have op : atWord (20137+2) = some .ECALL := sib_op 14 (by decide)
    have c2 : covers (20137+3) (gapJ 0 1536) = true := gap_code 14 (by decide)
    have c4 : covers 20142 (keyJ 14) = true := tail_code 14 (by decide)
    have pc0 : At 20096 s := pc
    refine (run_cut o td (n := 13) c0 pc0 cur row (by decide) (by decide)
      (ins.head (13+1) (by decide))).bind ?_
    rintro u ⟨pu,su,ru,cu,ccU,keepU,outU⟩
    have hu : StreamsL 48 u b fs := stream.move room.left
      (fun y lo => keepU y (Or.inr (by unfold proofBase at lo; omega))) cu ccU
    have awu : Away s u 1024 512 := fun z hz => keepU z (by omega)
    have insU : Inputs td o u x 1024 416 j 16 0 := by simpa using ins.part awu 0 16 (by decide)
    have svU : combine o.compression (readBuffer u (x+416*13+832) 32)
        (readBuffer u (x+416*13+832+32) 32) = v := by
      have h := insU.node 15 (by decide)
      rw [show x+416*15 = x+416*13+832 by omega] at h
      exact h.trans val
    have ru' : Row (x+416*13) (1024+32*(13+1)) (u.getReg .x6).toNat u := ru
    refine (sib_emit o (p := 20137) pu c1 op c2 (by decide) (by decide) (by decide) ru' hu room
      (by omega) (by omega) svU).bind ?_
    rintro t ⟨pt,st,rt,awt,ht⟩
    apply (key_cut o (q := 14) hq (p := 20142) pt c4 ht.cursor).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(su.trans st).trans sz.save,sz.x12.trans rt.dst,?_,?_,?_,kz⟩
    · exact ht.move room (fun y lo => congrFun mz y) cz ccZ
    · intro y hy hp
      rw [congrFun mz y,awt y (Or.inl (by unfold proofBase at hp; omega))]
      exact keepU y (by omega)
    · intro k hk ne
      have e1 : readBuffer u (1024+32*k) 32 = nodes (sparse td) o.compression (j+k) :=
        outU.at k (by omega) rfl rfl
      have e2 : readBuffer t (1024+32*k) 32 = readBuffer u (1024+32*k) 32 :=
        awt.digest (by omega) (by omega) (Or.inl (by omega))
      exact (same_digest mz (by omega) (by omega)).trans (e2.trans e1)
  · have c0 : covers 19968 (rowsU 416 0 13) = true := a_code 15 (by decide)
    have c1 : covers 20009 (sibJ 416) = true := sib_code 15 (by decide)
    have op : atWord (20009+2) = some .ECALL := sib_op 15 (by decide)
    have c2 : covers (20009+3) (gapJ 0 1536) = true := gap_code 15 (by decide)
    have c4 : covers 20014 (keyJ 15) = true := tail_code 15 (by decide)
    have pc0 : At 19968 s := pc
    refine (run_cut o td (n := 13) c0 pc0 cur row (by decide) (by decide)
      (ins.head (13+1) (by decide))).bind ?_
    rintro u ⟨pu,su,ru,cu,ccU,keepU,outU⟩
    have hu : StreamsL 48 u b fs := stream.move room.left
      (fun y lo => keepU y (Or.inr (by unfold proofBase at lo; omega))) cu ccU
    have awu : Away s u 1024 512 := fun z hz => keepU z (by omega)
    have insU : Inputs td o u x 1024 416 j 16 0 := by simpa using ins.part awu 0 16 (by decide)
    have svU : combine o.compression (readBuffer u (x+416*13+416) 32)
        (readBuffer u (x+416*13+416+32) 32) = v := by
      have h := insU.node 14 (by decide)
      rw [show x+416*14 = x+416*13+416 by omega] at h
      exact h.trans val
    have ru' : Row (x+416*13) (1024+32*(13+1)) (u.getReg .x6).toNat u := ru
    refine (sib_emit o (p := 20009) pu c1 op c2 (by decide) (by decide) (by decide) ru' hu room
      (by omega) (by omega) svU).bind ?_
    rintro t ⟨pt,st,rt,awt,ht⟩
    apply (key_cut o (q := 15) hq (p := 20014) pt c4 ht.cursor).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(su.trans st).trans sz.save,sz.x12.trans rt.dst,?_,?_,?_,kz⟩
    · exact ht.move room (fun y lo => congrFun mz y) cz ccZ
    · intro y hy hp
      rw [congrFun mz y,awt y (Or.inl (by unfold proofBase at hp; omega))]
      exact keepU y (by omega)
    · intro k hk ne
      have e1 : readBuffer u (1024+32*k) 32 = nodes (sparse td) o.compression (j+k) :=
        outU.at k (by omega) rfl rfl
      have e2 : readBuffer t (1024+32*k) 32 = readBuffer u (1024+32*k) 32 :=
        awt.digest (by omega) (by omega) (Or.inl (by omega))
      exact (same_digest mz (by omega) (by omega)).trans (e2.trans e1)
  · obtain ⟨m,hm⟩ : ∃ m, m = q/2 := ⟨_,rfl⟩
    have px := xorOneQ q hq
    have hA : lenA q = 6*m-1 := by unfold lenA; rw [if_neg (by omega),hm]
    have c1 : covers (variantAt q) (rowsU 416 0 (2*m-1)) = true := by
      have h := a_code q hq
      unfold rowsA at h; rw [if_neg (by omega),← hm] at h; exact h
    have c2 := sib_code q hq
    have op := sib_op q hq
    have c3 := gap_code q hq
    have c4 : covers (variantAt q + lenA q + 5) (rowsU 416 0 (13-2*m)) = true := by
      have h := b_code q hq
      unfold rowsB at h; rw [if_neg (by omega),← hm] at h; exact h
    have c5 : covers (variantAt q + 47 - 2) (padJ q) = true := by
      have h := tail_code q hq
      unfold tailJ at h; rw [if_neg (by omega)] at h; exact h
    have so : sibOff q = 416*((q ^^^ 1)+1-2*m) := by unfold sibOff; rw [if_neg (by omega),hm]
    have go : gapOff q = 416*(2*m+2-(q ^^^ 1)) := by unfold gapOff; rw [if_neg (by omega),hm]
    have gd : gapDst q = 1024+32*(2*m+2) := by unfold gapDst; rw [hm]
    rw [so] at c2
    rw [go,gd] at c3
    refine (run_cut o td (n := 2*m-1) c1 pc cur row (by decide) (by omega)
      (ins.head (2*m-1+1) (by omega))).bind ?_
    rintro u ⟨pu,su,ru,cu,ccU,keepU,outU⟩
    have hu : StreamsL 48 u b fs := stream.move room.left
      (fun y lo => keepU y (Or.inr (by unfold proofBase at lo; omega))) cu ccU
    have awu : Away s u 1024 512 := fun z hz => keepU z (by omega)
    have insU : Inputs td o u x 1024 416 j 16 0 := by simpa using ins.part awu 0 16 (by decide)
    have svU : combine o.compression
        (readBuffer u (x+416*(2*m-1)+416*((q ^^^ 1)+1-2*m)) 32)
        (readBuffer u (x+416*(2*m-1)+416*((q ^^^ 1)+1-2*m)+32) 32) = v := by
      have h := insU.node (q ^^^ 1) (by omega)
      rw [show x+416*(q ^^^ 1) = x+416*(2*m-1)+416*((q ^^^ 1)+1-2*m) by omega] at h
      exact h.trans val
    have pu' : At (variantAt q + lenA q) u := by
      rw [hA,show variantAt q + (6*m-1) = variantAt q + (3*(2*m-1)+2) by omega]; exact pu
    refine (sib_emit o pu' c2 op c3 (by omega) (by omega) (by omega) ru hu room (by omega)
      (by omega) svU).bind ?_
    rintro t ⟨pt,st,rt,awt,ht⟩
    have insT : Inputs td o t x 1024 416 j 16 0 := insU.away awt (fun i hi => by omega)
    have rt' : Row (x+416*(2*m+2)) (1024+32*(2*m+2)) (u.getReg .x6).toNat t := by
      have h := rt
      rwa [show x+416*(2*m-1)+416*((q ^^^ 1)+1-2*m)+416*(2*m+2-(q ^^^ 1)) = x+416*(2*m+2)
        by omega] at h
    refine (run_cut o td (n := 13-2*m) c4 pt ht.cursor rt' (by omega) (by omega)
      (insT.part (fun _ _ => rfl) (2*m+2) (13-2*m+1) (by omega))).bind ?_
    rintro w ⟨pw,sw,rw',cw,ccW,keepW,outW⟩
    have pw' : At (variantAt q + 47 - 2) w := by
      rw [show variantAt q + 47 - 2 = variantAt q + lenA q + 5 + (3*(13-2*m)+2) by omega]
      exact pw
    apply (pad_cut o hq pw' c5 cw).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨?_,((su.trans st).trans sw).trans sz.save,?_,?_,?_,?_,kz⟩
    · rw [show variantAt q + 47 = variantAt q + 47 - 2 + 2 by omega]; exact pz
    · rw [sz.x12,rw'.dst]; congr 1; omega
    · exact ht.move room (fun y lo => by
        rw [congrFun mz y]; exact keepW y (Or.inr (by unfold proofBase at lo; omega))) cz
        (ccZ.trans ccW)
    · intro y hy hp
      rw [congrFun mz y,keepW y (by omega),awt y (Or.inl (by unfold proofBase at hp; omega))]
      exact keepU y (by omega)
    · intro k hk ne
      rcases (show k < 2*m ∨ 2*m+2 ≤ k by omega) with below|above
      · have e1 : readBuffer u (1024+32*k) 32 = nodes (sparse td) o.compression (j+k) :=
          outU.at k (by omega) rfl rfl
        have e2 : readBuffer t (1024+32*k) 32 = readBuffer u (1024+32*k) 32 :=
          awt.digest (by omega) (by omega) (Or.inl (by omega))
        have e3 : readBuffer w (1024+32*k) 32 = readBuffer t (1024+32*k) 32 :=
          keepW.digest (by omega) (by omega) (Or.inl (by omega))
        exact (same_digest mz (by omega) (by omega)).trans (e3.trans (e2.trans e1))
      · exact (same_digest mz (by omega) (by omega)).trans
          (outW.at (k-(2*m+2)) (by omega) (by omega) (by omega))

theorem firstSource_far (i : Index) : firstSource i + 416*16 ≤ 34359738368 := by
  have lt : i.val < 16777216 := i.isLt
  unfold firstSource; omega

/-- `configure_stage` with the source address kept explicit. -/
theorem configure_first {lag : Nat} (o : Oracle) (td : TD) (i : Index) :
    Stage lag lag o td (fun s => (Chosen i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024) ∧ Consts s)
      (fun s => (Config td o i 1024 16 416 0 0 s ∧ s.getReg .x10 = bv (firstSource i)) ∧ Consts s)
      3055 3060 [] := by
  intro s b fs pc ⟨⟨pre,hole,dst⟩,k⟩ stored stream room
  have ok : linearOK s configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have g := pre.env
  have idx : (s.getReg .x19).toNat = i.val := by
    rw [pre.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := g.idx;have : i.val < 16777216 := i.isLt;omega)]
  let v := seq s configureJ
  have srcv : v.getReg .x10 = bv (firstSource i) := by
    change (s.getReg .x19 &&& signExtend12 4064) * s.getReg .x29 + s.getReg .x6 = _
    unfold HoleOffset at hole
    rw [k.x29,hole,← BitVec.add_assoc,rowSource g.idx,idx]
    rfl
  have pa : groupBase i 16 = firstParent i := by unfold groupBase firstParent;omega
  have c := stream.cursor
  have src := stored.first_inputs o i
  rw [← pa] at src
  have cut : FixedCut o s configureJ.length (price configureJ) 0
      (fun t => At 3060 t ∧ t = seq s configureJ) :=
    fixedStraight pc configure_code ok
  apply cut.reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil]
  have tagv : v.getReg .x5 = 0 := g.tag
  have cfg : Config td o i 1024 16 416 0 0 v :=
    ⟨⟨⟨g.tag,g.trap,g.pairs,g.idx⟩,pre.idx⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,rfl,dst⟩,
      firstSource i,_,row_any (firstSource i) 1024 (s := v) tagv srcv rfl dst rfl,src⟩
  exact ⟨pt,⟨⟨cfg,srcv⟩,⟨k.1,k.2.1,k.2.2⟩⟩,
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩

/-- The indirect jump into the variant selected by index bits one to four. The variant hashes
fifteen pairs, the height-one sibling straight into the record, loads the source of the
height-three sibling and continues with the hashes of that sibling. -/
theorem holed_stage (o : Oracle) (td : TD) (i : Index) :
    Stage 48 80 o td (fun s => (Config td o i 1024 16 416 0 0 s ∧
        s.getReg .x10 = bv (firstSource i)) ∧ Consts s)
      (fun s => (Holed td o i s ∧ s.getReg .x27 = bv (1024+32*localIndex i 1 16) ∧
        s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s)
      3060 (variantAt (i.val/2%16) + 48) [sibling td o i 1] := by
  intro s b fs pc ⟨⟨pre,src10⟩,k⟩ stored stream room
  obtain ⟨x0,c,row0,-⟩ := pre.src
  have row : Row (firstSource i) 1024 c s :=
    ⟨row0.tag,src10,row0.bytes,row0.dst,row0.kind,row0.count⟩
  have pa : groupBase i 16 = firstParent i := by unfold groupBase firstParent;omega
  have ins := stored.first_inputs o i
  rw [← pa] at ins
  have ch := pre.pick
  have lt : i.val < 16777216 := i.isLt
  have idx : (s.getReg .x19).toNat = i.val := by
    rw [ch.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ql : i.val/2%16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨w,step,pw,sw⟩ := sel_state s k.x4
  rw [idx] at pw
  have cur := stream.cursor
  have aw := room.left.fast
  obtain ⟨below,eq⟩ := local_address i (h := 1) (n := 16) (by decide) (by decide) (by decide)
  have val : nodes (sparse td) o.compression (groupBase i 16 + ((i.val/2%16) ^^^ 1)) =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1) := by
    rw [← eq]; rfl
  refine (fixedStraight (o := o) pc sel_code (selJ_ok s)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  refine (fixedOrd (o := o) pt sel_jump (by simp) step).reaches.bind ?_
  rintro _ rfl
  have roww : Row (firstSource i) 1024 c ((seq s selJ).setPC w) :=
    ⟨sw.stable.x5.trans row.tag,sw.x10.trans row.source,sw.stable.x11.trans row.bytes,
      sw.stable.x12.trans row.dst,sw.stable.x13.trans row.kind,sw.x6.trans row.count⟩
  have streamW : StreamsL 48 ((seq s selJ).setPC w) b fs := stream.move room.left
    (fun y _ => congrFun sw.mem y)
    ⟨sw.x15.trans cur.fast,sw.x22.trans cur.slow,sw.x23.trans cur.used⟩ sw.x24
  refine (variant_cut o td (v := nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1))
    ql pw streamW room roww (ins.same sw.mem) (le_trans (firstSource_far i) aw.1) val).bind ?_
  rintro t ⟨pt,st,dt,ht,memT,rows,key⟩
  have save : Save s t := sw.stable.save.trans st
  have holedT : Holed td o i t :=
    ⟨⟨ch.env.move save.rest save.x19,save.x19.trans ch.idx⟩,pre.ready.saved save dt,
      fun n hn ne => rows n hn ne⟩
  have frT : Frame s t :=
    ⟨save.rest,fun y lo hi => (memT y (Or.inr (by omega)) hi).trans (congrFun sw.mem y)⟩
  have keyT : t.getReg .x27 = bv (1024+32*localIndex i 1 16) := key
  have okq : linearOK t (quadJ (i.val/2%16)) := by
    simp only [quadJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight (o := o) pt (quad_code _ ql) okq).reaches.imp ?_
  rintro _ ⟨pm,rfl⟩
  have stM : Stable t (seq t (quadJ (i.val/2%16))) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have pm' : At (variantAt (i.val/2%16) + 48) (seq t (quadJ (i.val/2%16))) := by
    rw [show variantAt (i.val/2%16) + 48 = variantAt (i.val/2%16) + 47 + 1 by omega]
    exact pm
  have k27 : (seq t (quadJ (i.val/2%16))).getReg .x27 = t.getReg .x27 := rfl
  have e3 : (i.val/2%16)/4 = i.val/2^3 % 4 := by simp only [Nat.reducePow]; omega
  have x10m : (seq t (quadJ (i.val/2%16))).getReg .x10 = bv (1024+128*localIndex i 3 4) := by
    show (seq t (quadJ (i.val/2%16))).getReg .x10 = bv (1024+128*((i.val/2^3 % 4) ^^^ 1))
    rw [← e3]
    exact quad_value t _ ql
  have cu := ht.cursor
  have restM : Rest s (seq t (quadJ (i.val/2%16))) := save.rest.trans stM.save.rest
  refine ⟨pm',⟨⟨holedT.move stM (fun _ _ => rfl),k27.trans keyT,x10m⟩,k.move restM⟩,
    frT.trans ⟨stM.save.rest,fun _ _ _ => rfl⟩,?_⟩
  exact ht.move room (fun _ _ => rfl) ⟨cu.fast,cu.slow,cu.used⟩ rfl

/-- Rebuilt nodes at heights two to five are trimmed to 240 bits under `swapW23`. -/
theorem local_top (o : Oracle) (td : TD) (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    (GradedParent.C2.T.swapW23 (nodes (sparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1))).toNat < 2^(192+48) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have p2 : 4 ≤ 2^h := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) lo
  have p5 : 2^h ≤ 32 := by
    calc 2^h ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) hi
      _ = 32 := by norm_num
  have up : (LENGTH+i.val)/2^h < 8388608 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have dn : 524288 ≤ (LENGTH+i.val)/2^h := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc 524288 * 2^h ≤ 524288*32 := Nat.mul_le_mul_left _ p5
      _ ≤ LENGTH+i.val := by omega
  have xu : ((LENGTH+i.val)/2^h) ^^^ 1 < 8388608 := Nat.xor_lt_two_pow (n := 23) up (by decide)
  have xl : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
    have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
      have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
      simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  rw [rebuild_node o td _ xl (by omega), if_pos (by omega)]
  simp only [projected, if_neg (by decide : (1:Nat) ≠ 0), GradedParent.C2.T.wideStore,
    GradedParent.C2.T.swapW23_involutive, BitVec.toNat_append]
  simp
  exact BitVec.isLt _

theorem height1 (o : Oracle) (td : TD) (i : Index) :
    Stage 48 80 o td (fun s => (Chosen i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024) ∧ Consts s) (fun s => (Holed td o i s ∧
      s.getReg .x27 = bv (1024+32*localIndex i 1 16) ∧
      s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s) 3055 (variantAt (i.val/2%16) + 48) [sibling td o i 1] :=
  Stage.join (configure_first o td i) (holed_stage o td i)

end C20B
