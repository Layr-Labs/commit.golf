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


/-! The level-one node above the opened leaf is skipped: the indirect jump at word 3060
selects one of 32 `(q, p)` variants that hashes the height-one sibling `q^1` straight into
the record and the other 14 pairs into scratch directly from `x27`. `Holed` records every
level-one row outside the pair `{2m, 2m+1}` above the opened leaf. -/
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

/-- The level-one rows under the sibling at height `h` do not contain the skipped pair. -/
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
  have bound : p < 30272 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op tag
    (compression_inputP src bytes dst kind xa ya xb yb)).imp
  rintro _ rfl
  rw [dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

/-- The height-one sibling `q^1`: addressed directly from `x27` and compressed straight into
record slot `x15 + 48`, advancing `StreamsL` from lag 48 to lag 80 while keeping `x27`. -/
theorem sib_emit_x27 (o : Oracle) {s : MachineState} {pc0 x0 q p b : Nat} {fs : Fields}
    {v : Digest} (pc : At pc0 s) (c1 : covers pc0 (sibJ q p) = true)
    (op : atWord (pc0+2) = some .ECALL) (hq : q < 16) (hp : p < 2)
    (hbig : 32*p ≤ x0 + 416*q) (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64)
    (kind : s.getReg .x13 = 0) (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p))
    (stream : StreamsL 48 s b fs) (room : Room b (fs++[(8*32,v)]))
    (al : x0%8=0) (sz : x0+416*16 ≤ 68719476736)
    (val : combine o.compression (readBuffer s (x0+416*(q ^^^ 1)) 32)
      (readBuffer s (x0+416*(q ^^^ 1)+32) 32) = v) :
    Reaches o s (fun t => At (pc0+3) t ∧ Save s t ∧ Away s t (fastEnd fs) 32 ∧
      StreamsL 80 t b (fs++[(8*32,v)]) ∧ t.getReg .x27 = s.getReg .x27) := by
  have cur := stream.cursor
  have aw := room.left.fast
  have low := aw.1
  have back : fastEnd fs - 48 + 48 = fastEnd fs := Nat.sub_add_cancel (by omega)
  have fa : fastEnd (fs++[(8*32,v)]) = fastEnd fs + 32 := by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have extra : fastEnd fs + 32 ≤ b := by have h := room.fits; rw [fa] at h; exact h
  have cl : q ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hq (by decide)
  have ok1 : linearOK s (sibJ q p) := by
    simp only [sibJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (if q%2 = 0 then 416 + 32*p else 3680 + 32*p)) =
      bv (x0 + 416*(q ^^^ 1)) := by
    rw [k27]; exact sib_addr x0 q p hq hp hbig
  have sy : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (fastEnd fs) := by
    have e : s.getReg .x15 + signExtend12 (BitVec.ofNat 12 48) = bv (fastEnd fs - 48 + 48) := by
      rw [cur.fast,smallOff (by decide)]; exact BitVec.ofNat_add_ofNat _ _
    rw [back] at e; exact e
  refine (fixedStraight (o := o) pc c1 ok1).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  have pt' : At (pc0+2) (seq s (sibJ q p)) := by simpa [sibJ] using pt
  have e10 : (seq s (sibJ q p)).getReg .x10 = bv (x0 + 416*(q ^^^ 1)) := sx
  have e12 : (seq s (sibJ q p)).getReg .x12 = bv (fastEnd fs) := sy
  have mm : (seq s (sibJ q p)).mem = s.mem := rfl
  have val' : combine o.compression (readBuffer (seq s (sibJ q p)) (x0+416*(q ^^^ 1)) 32)
      (readBuffer (seq s (sibJ q p)) (x0+416*(q ^^^ 1)+32) 32) = v := by
    rw [same_digest mm (by omega) (by omega),same_digest mm (by omega) (by omega)]; exact val
  apply (compress_cutS o (x := x0+416*(q ^^^ 1)) (y := fastEnd fs) pt' op tag e10 bytes e12 kind
    (by omega) aw.2.2 (by omega) aw.2.1).reaches.imp
  rintro t ⟨pt2,rr⟩
  have h1 : StreamsL 48 (seq s (sibJ q p)) b fs :=
    ⟨stream.fast,stream.slow,stream.carry,⟨cur.fast,cur.slow,cur.used⟩⟩
  have h2 : StreamsL 48 t b fs := RowResult.streams h1 rr room.left extra
  have sv1 : Save s (seq s (sibJ q p)) :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have sr : SameRegs (seq s (sibJ q p)) t := ⟨fun z _ hi => rr.2.2 z (Or.inl (by omega)),rr.2.1⟩
  have away : Away s t (fastEnd fs) 32 := fun z hz => rr.2.2 z hz
  have read : readBuffer t (fastEnd fs) 32 = v := rr.1.trans val'
  have cp : Copied (fastEnd fs - 48) t t (fastEnd fs) (slowEnd b fs) (fill fs) (fastEnd fs) 32 :=
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,
      h2.cursor,fun _ _ => rfl,fun _ _ => rfl⟩
  have hfin : StreamsL 80 t b (fs++[(8*32,v)]) := by
    apply cp.streams h2 (by omega) (by decide) room
    intro k hk
    rw [← read]
    exact (read_digest_word _ _ _ aw.2.2 (by omega)).symm
  exact ⟨pt2,sv1.trans sr.stable.save,away,hfin,rr.2.1 .x27⟩

theorem startUpOff_cut (o : Oracle) {s : MachineState} {pc0 x0 q k p y a b u : Nat} (pc : At pc0 s)
    (cov : covers pc0 (startUpOff k p y) = true) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hy : y < 2048) (hbig : 32*p ≤ x0 + 416*q)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p)) (cur : Cursor a b u s) :
    Reaches o s (fun v => At (pc0+2) v ∧ Save s v ∧
      Row (x0 + 416*(q+k)) y (v.getReg .x6).toNat v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.mem = s.mem ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s (startUpOff k p y) := by
    simp only [startUpOff,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (416*k + 32*p)) = bv (x0 + 416*(q+k)) := by
    rw [k27]; exact startUpOff_addr x0 q k p hk1 hk2 hp hbig
  have sy : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = bv y := by
    rw [smallOff hy,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  apply (fixedStraight (o := o) pc cov ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    row_any _ _ tag sx bytes sy kind,⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl,rfl⟩

theorem startDownOff_cut (o : Oracle) {s : MachineState} {pc0 x0 q k p y a b u : Nat} (pc : At pc0 s)
    (cov : covers pc0 (startDownOff k p y) = true) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hp : p < 2)
    (hq : k ≤ q) (hy : y < 2048) (hbig : 32*p ≤ x0 + 416*q)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*q - 32*p)) (cur : Cursor a b u s) :
    Reaches o s (fun v => At (pc0+2) v ∧ Save s v ∧
      Row (x0 + 416*(q-k)) y (v.getReg .x6).toNat v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.mem = s.mem ∧ v.getReg .x27 = s.getReg .x27) := by
  have ok : linearOK s (startDownOff k p y) := by
    simp only [startDownOff,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : s.getReg .x27 + signExtend12 (BitVec.ofNat 12 (4096 - 416*k + 32*p)) = bv (x0 + 416*(q-k)) := by
    rw [k27]; exact startDownOff_addr x0 q k p hk1 hk2 hp hq hbig
  have sy : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = bv y := by
    rw [smallOff hy,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  apply (fixedStraight (o := o) pc cov ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  exact ⟨pv,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    row_any _ _ tag sx bytes sy kind,⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl,rfl⟩

theorem run_cut (o : Oracle) (td : TD) {p n x y c a b u j : Nat} {s : MachineState}
    (cov : covers p (rowsU 416 0 n) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y 416 j (n+1) 0) :
    Reaches o s (fun v => At (p+(3*n+2)) v ∧ Save s v ∧
      v.getReg .x12 = bv (y+32*(n+1)) ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧ HeapRow td o v y j (n+1)) := by
  apply (rebuild_rowsU o td (e := 0) (d := 416) (by decide) (by decide) (by decide) (by decide)
    n cov pc cur row ya yb ins).reaches.imp
  rintro v ⟨pv,sv,dv,cv,cc,keep,out,-,-⟩
  exact ⟨by rw [show p+(3*n+2) = p+(3+0)*n+(2+0) by omega]; exact pv,sv,dv,cv,cc,keep,out⟩

theorem run_cutUN (o : Oracle) (td : TD) {p n x y c a b u j : Nat} {s : MachineState}
    (cov : covers p (rowsUN 416 0 n) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y 416 j (n+1) 0) :
    Reaches o s (fun v => At (p+(3*n+1)) v ∧ Save s v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧ HeapRow td o v y j (n+1) ∧
      v.getReg .x27 = s.getReg .x27) := by
  apply (rebuild_rowsUN o td (e := 0) (d := 416) (by decide) (by decide) (by decide) (by decide)
    n cov pc cur row ya yb ins).reaches.imp
  rintro v ⟨pv,sv,cv,cc,keep,out,-,kv⟩
  exact ⟨by rw [show p+(3*n+1) = p+(3+0)*n+(1+0) by omega]; exact pv,sv,cv,cc,keep,out,kv⟩

theorem run_cutDown (o : Oracle) (td : TD) {p n x y c a b u j : Nat} {s : MachineState}
    (cov : covers p (rowsDown n) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row (x+416*n) (y+32*n) c s) (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y 416 j (n+1) 0) :
    Reaches o s (fun v => At (p+(3*n+2)) v ∧ Save s v ∧
      v.getReg .x12 = bv 1536 ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧ HeapRow td o v y j (n+1)) := by
  apply (rebuild_rowsDown o td n cov pc cur row ya yb ins).reaches.imp
  rintro v ⟨pv,sv,dv,cv,cc,keep,out⟩
  exact ⟨by rw [show p+(3*n+2) = p+3*n+2 by omega]; exact pv,sv,dv,cv,cc,keep,out⟩

/-- Value side of one variant: the height-one sibling `q^1` is emitted straight into the record
and every level-one row outside `{2m, 2m+1}` holds its heap node in scratch. -/
theorem variant_cut (o : Oracle) (td : TD) {s : MachineState} {r x0 b j : Nat} {fs : Fields}
    {v : Digest} (hr : r < 32) (pc : At (variantAt r) s) (stream : StreamsL 48 s b fs)
    (room : Room b (fs++[(8*32,v)]))
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (k27 : s.getReg .x27 = bv (x0 + 416*(r/2) - 32*(r%2))) (lo0 : 32 ≤ x0)
    (ins : Inputs td o s x0 1024 416 j 16 0) (far : x0+416*16 ≤ fastEnd fs)
    (val : nodes (sparse td) o.compression (j+((r/2) ^^^ 1)) = v) :
    Reaches o s (fun t => At (variantAt r + 46) t ∧ Save s t ∧ t.getReg .x12 = bv 1536 ∧
      StreamsL 80 t b (fs++[(8*32,v)]) ∧
      (∀ z : Word, (z.toNat < 1024 ∨ 1536 ≤ z.toNat) → z.toNat < proofBase → t.mem z = s.mem z) ∧
      ∀ k, k < 16 → k/2 ≠ (r/2)/2 →
        readBuffer t (1024+32*k) 32 = nodes (sparse td) o.compression (j+k)) := by
  have code := variant_code r hr
  set q := r / 2
  set p := r % 2
  set m := q / 2
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have hq : q < 16 := by omega
  have hm : m < 8 := by omega
  have al0 : x0%8=0 := by have h := (ins 0 (by decide)).1; omega
  have sz0 : x0+416*16 ≤ 68719476736 := by
    have aw := room.left.fast.2.1; omega
  have cl : q ^^^ 1 < 16 := Nat.xor_lt_two_pow (n := 4) hq (by decide)
  have sv : combine o.compression (readBuffer s (x0+416*(q ^^^ 1)) 32)
      (readBuffer s (x0+416*(q ^^^ 1)+32) 32) = v :=
    (ins.node (q ^^^ 1) cl).trans val
  unfold variantJ at code
  simp only [show r/2 = q from rfl, show r%2 = p from rfl, show q/2 = m from rfl,
    covers_append, show (sibJ q p).length = 2 from rfl, covers, Bool.and_eq_true, decide_eq_true_eq] at code
  obtain ⟨csib, op, crest⟩ := code
  refine (sib_emit_x27 o (x0 := x0) (q := q) (p := p) pc csib op hq hp (by omega)
    tag bytes kind k27 stream room al0 sz0 sv).bind ?_
  rintro u1 ⟨pu1,su1,aw1,hu1,ku1⟩
  have tag1 : u1.getReg .x5 = 0 := su1.rest.x5.trans tag
  have bytes1 : u1.getReg .x11 = 64 := su1.x11.trans bytes
  have kind1 : u1.getReg .x13 = 0 := su1.x13.trans kind
  have k271 : u1.getReg .x27 = bv (x0 + 416*q - 32*p) := ku1.trans k27
  have ins1 : Inputs td o u1 x0 1024 416 j 16 0 := ins.away aw1 (fun k hk => by omega)
  have pu1' : At (variantAt r + 2 + 1) u1 := pu1
  have lowF : proofBase ≤ fastEnd fs := room.left.fast.1
  rcases (show m = 0 ∨ m = 7 ∨ (0 < m ∧ m < 7) by omega) with eq0|eq7|⟨lo,hi⟩
  · simp only [eq0, ↓reduceIte, covers_append, show (startUpOff (2 - q) p 1088).length = 2 from rfl] at crest
    obtain ⟨c1,c2⟩ := crest
    refine (startUpOff_cut o (x0 := x0) (q := q) (k := 2 - q) pu1' c1 (by omega) (by omega) hp
      (by decide) (by omega) tag1 bytes1 kind1 k271 hu1.cursor).bind ?_
    rintro v ⟨pv,sv',rv,cv,cc,mv,-⟩
    have av : Away u1 v 1024 512 := fun z _ => congrFun mv z
    have rv' : Row (x0+416*2) (1024+32*2) (v.getReg .x6).toNat v := by
      rwa [show q + (2 - q) = 2 by omega] at rv
    apply (run_cut o td (n := 13) c2 pv cv rv' (by decide) (by decide)
      (ins1.part av 2 (13+1) (by decide))).imp
    rintro t ⟨pt,st,dt,ct,ccT,keep,out⟩
    refine ⟨by rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*13+2) by omega]; exact pt,
      su1.trans (sv'.trans st),dt,?_,?_,?_⟩
    · exact hu1.move room (fun y lo => by
        rw [keep y (Or.inr (by unfold proofBase at lo; omega)), congrFun mv y]) ct (ccT.trans cc)
    · intro y hy hp'
      rw [keep y (by omega), congrFun mv y]
      exact aw1 y (Or.inl (by unfold proofBase at hp' lowF; omega))
    · intro k hk ne
      exact out.at (k-2) (by omega) (by omega) (by omega)
  · simp only [eq7, show ¬(7 = 0) by decide, ↓reduceIte, covers_append,
      show (startDownOff (q - 13) p 1440).length = 2 from rfl] at crest
    obtain ⟨c1,c2⟩ := crest
    refine (startDownOff_cut o (x0 := x0) (q := q) (k := q - 13) pu1' c1 (by omega) (by omega) hp
      (by omega) (by decide) (by omega) tag1 bytes1 kind1 k271 hu1.cursor).bind ?_
    rintro v ⟨pv,sv',rv,cv,cc,mv,-⟩
    have rv' : Row (x0+416*13) (1024+32*13) (v.getReg .x6).toNat v := by
      rwa [show q - (q - 13) = 13 by omega] at rv
    apply (run_cutDown o td (n := 13) c2 pv cv rv' (by decide) (by decide)
      ((ins1.same mv).head (13+1) (by decide))).imp
    rintro t ⟨pt,st,dt,ct,ccT,keep,out⟩
    refine ⟨by rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*13+2) by omega]; exact pt,
      su1.trans (sv'.trans st),dt,?_,?_,?_⟩
    · exact hu1.move room (fun y lo => by
        rw [keep y (Or.inr (by unfold proofBase at lo; omega)), congrFun mv y]) ct (ccT.trans cc)
    · intro y hy hp'
      rw [keep y (by omega), congrFun mv y]
      exact aw1 y (Or.inl (by unfold proofBase at hp' lowF; omega))
    · intro k hk ne
      exact out.at k (by omega) (by omega) (by omega)
  · simp only [show ¬(m = 0) by omega, show ¬(m = 7) by omega, ↓reduceIte,
      covers_append, rowsUN_len0, show (startUpOff _ p _).length = 2 from rfl,
      show (startDownOff _ p _).length = 2 from rfl] at crest
    obtain ⟨c1,c2,c3,c4⟩ := crest
    refine (startUpOff_cut o (x0 := x0) (q := q) (k := 2*m + 2 - q) pu1' c1 (by omega) (by omega) hp
      (by omega) (by omega) tag1 bytes1 kind1 k271 hu1.cursor).bind ?_
    rintro v ⟨pv,sv',rv,cv,cc,mv,kv⟩
    have av : Away u1 v 1024 512 := fun z _ => congrFun mv z
    have rv' : Row (x0+416*(2*m+2)) (1024+32*(2*m+2)) (v.getReg .x6).toNat v := by
      rwa [show q + (2*m + 2 - q) = 2*m + 2 by omega] at rv
    refine (run_cutUN o td (n := 13-2*m) c2 pv cv rv' (by omega) (by omega)
      (ins1.part av (2*m+2) (13-2*m+1) (by omega))).bind ?_
    rintro t ⟨pt,st,ct,ccT,keep1,out1,kt⟩
    have svt := sv'.trans st
    refine (startDownOff_cut o (x0 := x0) (q := q) (k := q - (2*m - 1)) pt c3 (by omega) (by omega) hp
      (by omega) (by omega) (by omega)
      (svt.rest.x5.trans tag1) (svt.x11.trans bytes1) (svt.x13.trans kind1)
      ((kt.trans kv).trans k271) ct).bind ?_
    rintro w ⟨pw,sw,rw',cw,ccW,mw,-⟩
    have rw'' : Row (x0+416*(2*m-1)) (1024+32*(2*m-1)) (w.getReg .x6).toNat w := by
      rwa [show q - (q - (2*m - 1)) = 2*m - 1 by omega] at rw'
    have awW : Away u1 w 1024 512 := by
      intro z hz
      rw [congrFun mw z,keep1 z (by omega),congrFun mv z]
    have insW : Inputs td o w x0 1024 416 j (2*m-1+1) 0 := by
      have h := ins1.part awW 0 (2*m-1+1) (by omega)
      simpa using h
    apply (run_cutDown o td (n := 2*m-1) c4 pw cw rw'' (by decide) (by omega) insW).imp
    rintro z ⟨pz,sz,dz,cz,ccZ,keep2,out2⟩
    refine ⟨by rw [show variantAt r + 46 = variantAt r + 2 + 1 + 2 + (3*(13-2*m)+1) + 2 + (3*(2*m-1)+2) by omega]; exact pz,
      su1.trans ((svt.trans sw).trans sz),dz,?_,?_,?_⟩
    · exact hu1.move room (fun y lo => by
        rw [keep2 y (Or.inr (by unfold proofBase at lo; omega)), awW y (Or.inr (by unfold proofBase at lo; omega))])
        cz (ccZ.trans (ccW.trans (ccT.trans cc)))
    · intro y hy hp'
      rw [keep2 y (by omega), awW y (by omega)]
      exact aw1 y (Or.inl (by unfold proofBase at hp' lowF; omega))
    · intro k hk ne
      rcases (show k < 2*m ∨ 2*m+2 ≤ k by omega) with below|above
      · exact out2.at k (by omega) rfl rfl
      · have e1 : readBuffer t (1024+32*k) 32 = nodes (sparse td) o.compression (j+k) :=
          out1.at (k-(2*m+2)) (by omega) (by omega) (by omega)
        have e2 : readBuffer w (1024+32*k) 32 = readBuffer t (1024+32*k) 32 :=
          same_digest mw (by omega) (by omega)
        have e3 : readBuffer z (1024+32*k) 32 = readBuffer w (1024+32*k) 32 :=
          keep2.digest (by omega) (by omega) (Or.inr (by omega))
        exact e3.trans (e2.trans e1)

theorem firstSource_far (i : Index) : firstSource i + 416*16 ≤ 34359738368 := by
  have lt : i.val < 16777216 := i.isLt
  unfold firstSource; omega

/-- The indirect jump into the variant selected by index bits zero to four. The variant hashes
the height-one sibling straight into the record, hashes the other 14 pairs directly from `x27`,
loads the source of the height-three sibling and continues with the hashes of that sibling. -/
theorem holed_stage (o : Oracle) (td : TD) (i : Index) :
    Stage 48 80 o td (fun s => (OnPair i s ∧ Ready 0 1024 s) ∧ Consts s)
      (fun s => (Holed td o i s ∧
        s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s)
      3057 (variantAt (i.val%32) + 47) [sibling td o i 1] := by
  intro s b fs pc ⟨⟨onp,ready⟩,k⟩ stored stream room
  have ch := onp.1
  have lt : i.val < 16777216 := i.isLt
  have idx : (s.getReg .x19).toNat = i.val := by
    rw [ch.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rl : i.val%32 < 32 := Nat.mod_lt _ (by decide)
  have ql : (i.val%32)/2 < 16 := by omega
  have eqq : (i.val%32)/2 = i.val/2%16 := by omega
  obtain ⟨w,step,pw,sw⟩ := sel_state s k.x4
  rw [idx] at pw
  have cur := stream.cursor
  have aw := room.left.fast
  obtain ⟨below,eq⟩ := local_address i (h := 1) (n := 16) (by decide) (by decide) (by decide)
  have val : nodes (sparse td) o.compression (groupBase i 16 + (((i.val%32)/2) ^^^ 1)) =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1) := by
    rw [eqq, ← eq]; rfl
  refine (fixedStraight (o := o) pc sel_code (selJ_ok s)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  refine (fixedOrd (o := o) pt sel_jump (by simp) step).reaches.bind ?_
  rintro _ rfl
  have pa : groupBase i 16 = firstParent i := by unfold groupBase firstParent; omega
  have ins := stored.first_inputs o i
  rw [← pa] at ins
  have xeq : 4311744512+pairAt i+176-32*(i.val%2) = firstSource i + 416*((i.val%32)/2) - 32*((i.val%32)%2) := by
    unfold firstSource pairAt; omega
  have k27w : ((seq s selJ).setPC w).getReg .x27 =
      bv (firstSource i + 416*((i.val%32)/2) - 32*((i.val%32)%2)) :=
    sw.x27.trans (onp.2.trans (congrArg bv xeq))
  have streamW : StreamsL 48 ((seq s selJ).setPC w) b fs := stream.move room.left
    (fun y _ => congrFun sw.mem y)
    ⟨sw.x15.trans cur.fast,sw.x22.trans cur.slow,sw.x23.trans cur.used⟩ sw.x24
  refine (variant_cut o td (v := nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1))
    rl pw streamW room (sw.stable.x5.trans ready.tag) (sw.stable.x11.trans ready.bytes)
    (sw.stable.x13.trans ready.kind) k27w (by unfold firstSource; omega)
    (ins.same sw.mem) (le_trans (firstSource_far i) aw.1) val).bind ?_
  rintro t ⟨pt,st,dt,ht,memT,rows⟩
  have save : Save s t := sw.stable.save.trans st
  have holedT : Holed td o i t :=
    ⟨⟨ch.env.move save.rest save.x19,save.x19.trans ch.idx⟩,ready.saved save dt,
      fun n hn ne => rows n hn (by omega)⟩
  have frT : Frame s t :=
    ⟨save.rest,fun y lo hi => (memT y (Or.inr (by omega)) hi).trans (congrFun sw.mem y)⟩
  have okq : linearOK t (quadJ ((i.val%32)/2)) := by
    simp only [quadJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight (o := o) pt (quad_code _ rl) okq).reaches.imp ?_
  rintro _ ⟨pm,rfl⟩
  have stM : Stable t (seq t (quadJ ((i.val%32)/2))) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have pm' : At (variantAt (i.val%32) + 47) (seq t (quadJ ((i.val%32)/2))) := by
    rw [show variantAt (i.val%32) + 47 = variantAt (i.val%32) + 46 + 1 by omega]
    exact pm
  have e3 : ((i.val%32)/2)/4 = i.val/2^3 % 4 := by simp only [Nat.reducePow]; omega
  have x10m : (seq t (quadJ ((i.val%32)/2))).getReg .x10 = bv (1024+128*localIndex i 3 4) := by
    show (seq t (quadJ ((i.val%32)/2))).getReg .x10 = bv (1024+128*((i.val/2^3 % 4) ^^^ 1))
    rw [← e3]
    exact quad_value t _ ql
  have cu := ht.cursor
  have restM : Rest s (seq t (quadJ ((i.val%32)/2))) := save.rest.trans stM.save.rest
  refine ⟨pm',⟨⟨holedT.move stM (fun _ _ => rfl),x10m⟩,k.move restM⟩,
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
    Stage 48 80 o td (fun s => (OnPair i s ∧ HoleOffset s ∧ s.getReg .x12 = bv 1024) ∧ Consts s)
      (fun s => (Holed td o i s ∧ s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s)
      3055 (variantAt (i.val%32) + 47) [sibling td o i 1] :=
  Stage.join (configure_stage o td i) (holed_stage o td i)

end C20B
