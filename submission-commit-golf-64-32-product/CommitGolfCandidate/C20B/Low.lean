import CommitGolfCandidate.C20B.Scratch
import CommitGolfCandidate.C20B.EmitK

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048


/-! The level-one node above the opened leaf is skipped: the indirect jump at word 3063
selects the variant that hashes the other fifteen pairs. `Holed` records what the sibling
subtrees need: every level-one row except the one above the opened leaf. -/
structure Holed (td : TD) (o : Oracle) (i : Index) (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready 0 1536 s
  row : ∀ k, k < 16 → k ≠ i.val/2%16 →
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
    (k : Nat) (hk : k < 16) (ne : k ≠ i.val/2%16) {a b : Nat} (ea : a = 1024+32*k)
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

/-- The height-one sibling is not the skipped row. -/
theorem Holed.one {td : TD} {o : Oracle} {i : Index} {s : MachineState} (H : Holed td o i s) :
    readBuffer s (1024+32*localIndex i 1 16) 32 =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1) := by
  obtain ⟨below,eq⟩ := local_address i (h := 1) (n := 16) (by decide) (by decide) (by decide)
  rw [← eq]
  refine H.row _ below ?_
  have px := xor_one_cases (i.val/2%16)
  have e : localIndex i 1 16 = (i.val/2%16) ^^^ 1 := rfl
  rw [e]
  omega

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

/-- Value side of one variant: every level-one row except row `q` holds its heap node. -/
theorem variant_cut (o : Oracle) (td : TD) {s : MachineState} {q x c a b u j : Nat} (hq : q < 16)
    (pc : At (variantAt q) s) (cur : Cursor a b u s) (row : Row x 1024 c s)
    (ins : Inputs td o s x 1024 416 j 16 0) :
    Reaches o s (fun v => At (variantAt q + 47) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v 1024 512 ∧
      (∀ k, k < 16 → k ≠ q →
        readBuffer v (1024+32*k) 32 = nodes (sparse td) o.compression (j+k)) ∧
      v.getReg .x27 = bv (1024+32*(q ^^^ 1))) := by
  have code := variant_code q hq
  rcases (show q = 0 ∨ q = 15 ∨ (0 < q ∧ q < 15) by omega) with rfl|rfl|⟨lo,hi⟩
  · have cov : covers 21952 (hopJ 416 32 ++ (rowsU 416 0 14 ++ keyJ 0)) = true := code
    rw [covers_append,covers_append] at cov
    have c2 : covers 21954 (rowsU 416 0 14) = true := cov.2.1
    have c3 : covers 21998 (keyJ 0) = true := cov.2.2
    have pc0 : At 21952 s := pc
    refine (hop_cut o pc0 cov.1 (by decide) (by decide) row cur).bind ?_
    rintro v ⟨pv,sv,rv,cv,cc,mv⟩
    have av : Away s v 1024 512 := fun z _ => congrFun mv z
    have rv' : Row (x+416*1) (1024+32*1) c v := rv
    refine (run_cut o td (n := 14) c2 pv cv rv' (by decide) (by decide)
      (ins.part av 1 (14+1) (by decide))).bind ?_
    rintro t ⟨pt,st,rt,ct,ccT,keep,out⟩
    apply (key_cut o (q := 0) hq (p := 21998) pt c3 ct).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(sv.trans st).trans sz.save,sz.x12.trans rt.dst,cz,ccZ.trans (ccT.trans cc),?_,?_,kz⟩
    · intro w hw
      rw [congrFun mz w,keep w (by omega),congrFun mv w]
    · intro k hk ne
      exact (same_digest mz (by omega) (by omega)).trans
        (out.at (k-1) (by omega) (by omega) (by omega))
  · have cov : covers 20992 (rowsU 416 0 14 ++ (hopJ 0 32 ++ keyJ 15)) = true := code
    rw [covers_append,covers_append] at cov
    have c2 : covers 21036 (hopJ 0 32) = true := cov.2.1
    have c3 : covers 21038 (keyJ 15) = true := cov.2.2
    have pc0 : At 20992 s := pc
    refine (run_cut o td (n := 14) cov.1 pc0 cur row (by decide) (by decide)
      (ins.head (14+1) (by decide))).bind ?_
    rintro v ⟨pv,sv,rv,cv,cc,keep,out⟩
    refine (hop_cut o (p := 21036) pv c2 (by decide) (by decide) rv cv).bind ?_
    rintro t ⟨pt,st,rt,ct,ccT,mt⟩
    apply (key_cut o (q := 15) hq (p := 21038) pt c3 ct).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨pz,(sv.trans st).trans sz.save,sz.x12.trans rt.dst,cz,ccZ.trans (ccT.trans cc),?_,?_,kz⟩
    · intro w hw
      rw [congrFun mz w,congrFun mt w,keep w (by omega)]
    · intro k hk ne
      exact (same_digest mz (by omega) (by omega)).trans ((same_digest mt (by omega) (by omega)).trans
        (out.at k (by omega) (by omega) (by omega)))
  · unfold variantJ at code
    rw [if_neg (by omega),if_neg (by omega),covers_append,covers_append,covers_append,
      rowsU_len0,rowsU_len0,show (hopJ 832 32).length = 2 from rfl] at code
    obtain ⟨c1,c2,c3,c4⟩ := code
    refine (run_cut o td (n := q-1) c1 pc cur row (by decide) (by omega)
      (ins.head (q-1+1) (by omega))).bind ?_
    rintro v ⟨pv,sv,rv,cv,cc,keep1,out1⟩
    refine (hop_cut o pv c2 (by decide) (by decide) rv cv).bind ?_
    rintro t ⟨pt,st,rt,ct,ccT,mt⟩
    have awt : Away s t 1024 512 := by
      intro w hw
      rw [congrFun mt w,keep1 w (by omega)]
    have rt' : Row (x+416*(q+1)) (1024+32*(q+1)) (v.getReg .x6).toNat t := by
      have h := rt
      rwa [show x+416*(q-1)+832 = x+416*(q+1) by omega,
        show 1024+32*(q-1+1)+32 = 1024+32*(q+1) by omega] at h
    refine (run_cut o td (n := 14-q) c3 pt ct rt' (by omega) (by omega)
      (ins.part awt (q+1) (14-q+1) (by omega))).bind ?_
    rintro w ⟨pw,sw,rw',cw,ccW,keep2,out2⟩
    apply (pad_cut o hq pw c4 cw).imp
    rintro z ⟨pz,sz,cz,ccZ,mz,kz⟩
    refine ⟨?_,((sv.trans st).trans sw).trans sz.save,?_,cz,
      ccZ.trans (ccW.trans (ccT.trans cc)),?_,?_,kz⟩
    · rw [show variantAt q + 47 = variantAt q + (3*(q-1)+2) + 2 + (3*(14-q)+2) + 2 by omega]
      exact pz
    · rw [sz.x12,rw'.dst]; congr 1; omega
    · intro y hy
      rw [congrFun mz y,keep2 y (by omega),congrFun mt y,keep1 y (by omega)]
    · intro k hk ne
      rcases (show k < q ∨ q < k by omega) with below|above
      · have e1 : readBuffer v (1024+32*k) 32 = nodes (sparse td) o.compression (j+k) :=
          out1.at k (by omega) rfl rfl
        have e2 : readBuffer t (1024+32*k) 32 = readBuffer v (1024+32*k) 32 :=
          same_digest mt (by omega) (by omega)
        have e3 : readBuffer w (1024+32*k) 32 = readBuffer t (1024+32*k) 32 :=
          keep2.digest (by omega) (by omega) (Or.inl (by omega))
        exact (same_digest mz (by omega) (by omega)).trans (e3.trans (e2.trans e1))
      · exact (same_digest mz (by omega) (by omega)).trans
          (out2.at (k-q-1) (by omega) (by omega) (by omega))

theorem node_emit (o : Oracle) (td : TD) (i : Index) {p : Nat} (cov : covers p nodeWords = true) :
    Stage 48 80 o td (fun s => Holed td o i s ∧ s.getReg .x27 = bv (1024+32*localIndex i 1 16))
      (fun s => Holed td o i s ∧ s.getReg .x27 = bv (1024+32*localIndex i 1 16))
      p (p+8) [sibling td o i 1] := by
  intro s b fs pc pre _ stream room
  obtain ⟨layer,key⟩ := pre
  obtain ⟨below,-⟩ := local_address i (h := 1) (n := 16) (by decide) (by decide) (by decide)
  have read := layer.one
  obtain ⟨y,hy⟩ : ∃ y, y = 1024+32*localIndex i 1 16 := ⟨_,rfl⟩
  rw [← hy] at read
  have src : s.getReg .x27 = bv y := hy ▸ key
  have al : y%8=0 := by omega
  have lim : y+32 ≤ 8192 := by omega
  have aw := room.left.fast
  have low := aw.1
  have back : fastEnd fs - 48 + 48 = fastEnd fs :=
    Nat.sub_add_cancel (by omega)
  apply (nodeWords_cut o pc cov stream.cursor src (by omega) al aw back
    (le_trans (by omega : y+32 ≤ 34359738368) aw.1)).reaches.imp
  rintro t ⟨pt,ct,kt⟩
  have keep : ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
    fun z hi => ct.keep z (Or.inl (hi.trans_le aw.1))
  refine ⟨pt,⟨layer.move ct.stable keep,kt.trans key⟩,ct.frame aw.1,?_⟩
  apply ct.streams (v := nodes (sparse td) o.compression (((LENGTH+i.val)/2^1) ^^^ 1))
    stream (by change fastEnd fs - 48 + 80 = _; omega) (by decide) room
  intro k hk
  rw [← read]
  exact (read_digest_word _ _ _ al (by omega)).symm

/-- The indirect jump into the variant selected by index bits one to four. The variant hashes
fifteen pairs, copies the height-one sibling, loads the source of the height-three sibling
and jumps back. -/
theorem holed_stage (o : Oracle) (td : TD) (i : Index) :
    Stage 48 80 o td (fun s => Config td o i 1024 16 416 0 0 s ∧ Consts s)
      (fun s => (Holed td o i s ∧ s.getReg .x27 = bv (1024+32*localIndex i 1 16) ∧
        s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s)
      3060 3120 [sibling td o i 1] := by
  intro s b fs pc ⟨pre,k⟩ stored stream room
  obtain ⟨x,c,row,ins⟩ := pre.src
  have ch := pre.pick
  have lt : i.val < 16777216 := i.isLt
  have idx : (s.getReg .x19).toNat = i.val := by
    rw [ch.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ql : i.val/2%16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨w,step,pw,sw⟩ := sel_state s k.x4
  rw [idx] at pw
  have cur := stream.cursor
  refine (fixedStraight (o := o) pc sel_code (selJ_ok s)).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  refine (fixedOrd (o := o) pt sel_jump (by simp) step).reaches.bind ?_
  rintro _ rfl
  have roww : Row x 1024 c ((seq s selJ).setPC w) :=
    ⟨sw.stable.x5.trans row.tag,sw.x10.trans row.source,sw.stable.x11.trans row.bytes,
      sw.stable.x12.trans row.dst,sw.stable.x13.trans row.kind,sw.x6.trans row.count⟩
  refine (variant_cut o td ql pw ⟨sw.x15.trans cur.fast,sw.x22.trans cur.slow,sw.x23.trans cur.used⟩
    roww (ins.same sw.mem)).bind ?_
  rintro t ⟨pt,st,dt,ct,cc,aw,rows,key⟩
  have save : Save s t := sw.stable.save.trans st
  have holedT : Holed td o i t :=
    ⟨⟨ch.env.move save.rest save.x19,save.x19.trans ch.idx⟩,pre.ready.saved save dt,
      fun n hn ne => rows n hn ne⟩
  have frT : Frame s t :=
    ⟨save.rest,fun y lo _ => (aw y (Or.inr (by omega))).trans (congrFun sw.mem y)⟩
  have streamT : StreamsL 48 t b fs := stream.move room.left
    (fun y lo => (aw y (Or.inr (by unfold proofBase at lo; omega))).trans (congrFun sw.mem y))
    ⟨ct.fast,ct.slow,ct.used⟩ (cc.trans sw.x24)
  have keyT : t.getReg .x27 = bv (1024+32*localIndex i 1 16) := key
  refine (node_emit o td i (node_code _ ql) pt ⟨holedT,keyT⟩ (frT.stored stored) streamT room).bind ?_
  rintro u ⟨pu,⟨holedU,keyU⟩,frU,streamU⟩
  have pu' : At (variantAt (i.val/2%16) + 55) u := by
    rw [show variantAt (i.val/2%16) + 55 = variantAt (i.val/2%16) + 47 + 8 by omega]
    exact pu
  have okq : linearOK u (quadJ (i.val/2%16)) := by
    simp only [quadJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight (o := o) pu' (quad_code _ ql) okq).reaches.bind ?_
  rintro _ ⟨pm,rfl⟩
  have stM : Stable u (seq u (quadJ (i.val/2%16))) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have pm' : At (variantAt (i.val/2%16) + 56) (seq u (quadJ (i.val/2%16))) := by
    rw [show variantAt (i.val/2%16) + 56 = variantAt (i.val/2%16) + 55 + 1 by omega]
    exact pm
  refine (fixedOrd (o := o) pm' (variant_jal _ ql) (by simp)
    (t := execInstrBr (seq u (quadJ (i.val/2%16)))
      (.JAL .x0 (BitVec.ofNat 21 (2021600+256*(i.val/2%16))))) rfl).reaches.imp ?_
  rintro _ rfl
  have jz := jal_same (seq u (quadJ (i.val/2%16))) (BitVec.ofNat 21 (2021600+256*(i.val/2%16)))
  have stZ := stM.trans jz.stable
  have k27 : (seq u (quadJ (i.val/2%16))).getReg .x27 = u.getReg .x27 := rfl
  have e3 : (i.val/2%16)/4 = i.val/2^3 % 4 := by simp only [Nat.reducePow]; omega
  have x10z : (execInstrBr (seq u (quadJ (i.val/2%16)))
      (.JAL .x0 (BitVec.ofNat 21 (2021600+256*(i.val/2%16))))).getReg .x10 =
      bv (1024+128*localIndex i 3 4) := by
    have h := (jz.reg .x10).trans (quad_value u _ ql)
    rw [e3] at h
    exact h
  have cu := streamU.cursor
  have restZ : Rest s (execInstrBr (seq u (quadJ (i.val/2%16)))
      (.JAL .x0 (BitVec.ofNat 21 (2021600+256*(i.val/2%16))))) :=
    save.rest.trans (frU.rest.trans stZ.save.rest)
  refine ⟨pc_branch pm' _ rfl (variant_dest _ ql),
    ⟨⟨holedU.move stZ (fun _ _ => rfl),(jz.reg _).trans (k27.trans keyU),x10z⟩,k.move restZ⟩,
    frT.trans (frU.trans ⟨stZ.save.rest,fun _ _ _ => rfl⟩),?_⟩
  exact streamU.move room (fun _ _ => rfl)
    ⟨(jz.reg _).trans cu.fast,(jz.reg _).trans cu.slow,(jz.reg _).trans cu.used⟩ (jz.reg _)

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
      s.getReg .x10 = bv (1024+128*localIndex i 3 4)) ∧ Consts s) 3055 3120 [sibling td o i 1] :=
  Stage.join (configure_stage o td i) (holed_stage o td i)

end C20B
