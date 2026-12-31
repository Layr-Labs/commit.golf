import CommitGolfCandidate.C20B.Low
import CommitGolfCandidate.C20B.FieldCutAB
import CommitGolfCandidate.C20B.FieldCutX
import CommitGolfCandidate.C19B.OpenChain

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! Sibling subtrees (value side). Every sibling at heights two to four is rebuilt from
its own level-one nodes; the scratch rows written so far are tracked as a list of
`(address, first heap index, count)` facts, all below the write pointer `x12`, so each
new row (written at or above `x12`) leaves them intact. -/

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

theorem HeapRow.sub {td : TD} {o : Oracle} {s : MachineState} {x j n a m : Nat}
    (h : HeapRow td o s x j n) (le : a+m ≤ n) : HeapRow td o s (x+32*a) (j+a) m := by
  intro k hk
  rw [show x+32*a+32*k = x+32*(a+k) by ring,show j+a+k = j+(a+k) by ring]
  exact h _ (by omega)

theorem HeapRow.inputsS {s : MachineState} {td : TD} {o : Oracle} {x y j n : Nat}
    (h : HeapRow td o s x (2*j) (2*n)) (al : x%8=0)
    (sep : x+64*n ≤ y) (yb : y ≤ 8192) (lo : 524288 ≤ j) (hi : j+n ≤ LENGTH/2) :
    Inputs td o s x y 64 j n 1 := by
  intro i hi'
  dsimp only
  refine ⟨by omega,by omega,Or.inl (by omega),by omega,by omega,
    (ite_eq_left (by omega)).symm,?_,?_⟩
  · rw [show x+64*i=x+32*(2*i) by omega,show 2*(j+i)=2*j+2*i by omega]
    exact h _ (by omega)
  · rw [show x+64*i+32=x+32*(2*i+1) by omega,show 2*(j+i)+1=2*j+(2*i+1) by omega]
    exact h _ (by omega)

def Rows (td : TD) (o : Oracle) (s : MachineState) (w : Nat) (l : List (Nat × Nat × Nat)) : Prop :=
  ∀ r ∈ l, HeapRow td o s r.1 r.2.1 r.2.2 ∧ r.1%8=0 ∧ r.1+32*r.2.2 ≤ w

structure Built (regBase : Nat) (td : TD) (o : Oracle) (i : Index) (w : Nat) (l : List (Nat × Nat × Nat))
    (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready regBase w s
  rows : Rows td o s w l
  lim : w ≤ 8192
  wa : w%8=0

theorem Built.move {regBase : Nat} {td : TD} {o : Oracle} {i : Index} {w : Nat} {l : List (Nat × Nat × Nat)}
    {s v : MachineState} (h : Built regBase td o i w l s) (st : Stable s v)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : Built regBase td o i w l v := by
  refine ⟨h.pick.stable st,h.ready.saved st.save (st.x12.trans h.ready.dst),fun r hr => ?_,h.lim,h.wa⟩
  obtain ⟨a,b,c⟩ := h.rows r hr
  exact ⟨a.keep b (by have := h.lim; omega) keep,b,c⟩

theorem Stage.mono {l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q P' Q' : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : Stage l₁ l₂ o td P Q p q l) (f : ∀ s, P' s → P s) (g : ∀ s, Q s → Q' s) :
    Stage l₁ l₂ o td P' Q' p q l := by
  intro s b fs pc pre stored stream room
  apply (h pc (f s pre) stored stream room).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,g t qt,fr,wt⟩

theorem built_entry {td : TD} {o : Oracle} {i : Index} {s : MachineState}
    (h : Holed td o i s) : Built 0 td o i 1536
      [(1024+64*localIndex i 2 8,2*(((LENGTH+i.val)/2^2) ^^^ 1),2),
       (1024+128*localIndex i 3 4,2*(2*(((LENGTH+i.val)/2^3) ^^^ 1)),2*2),
       (1024+256*localIndex i 4 2,2*(4*(((LENGTH+i.val)/2^4) ^^^ 1)),2*4)] s := by
  have b2 := (local_address i (h := 2) (n := 8) (by decide) (by decide) rfl).1
  have b3 := (local_address i (h := 3) (n := 4) (by decide) (by decide) rfl).1
  have b4 := (local_address i (h := 4) (n := 2) (by decide) (by decide) rfl).1
  have r2 : HeapRow td o s (1024+64*localIndex i 2 8) (2*(((LENGTH+i.val)/2^2) ^^^ 1)) 2 := by
    have r := h.sub (h := 2) (nn := 8) (C := 1) (K := 64) (by decide) (by decide) rfl rfl rfl
    simpa using r
  refine ⟨h.pick,h.ready,?_,by decide,by decide⟩
  intro r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨r2,by show (1024+64*localIndex i 2 8)%8=0; omega,
      by show 1024+64*localIndex i 2 8+32*2 ≤ 1536; omega⟩
  · exact ⟨h.sub (by decide) (by decide) rfl rfl rfl,by show (1024+128*localIndex i 3 4)%8=0; omega,
      by show 1024+128*localIndex i 3 4+32*(2*2) ≤ 1536; omega⟩
  · exact ⟨h.sub (by decide) (by decide) rfl rfl rfl,by show (1024+256*localIndex i 4 2)%8=0; omega,
      by show 1024+256*localIndex i 4 2+32*(2*4) ≤ 1536; omega⟩

theorem target_range (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    2^(24-h) ≤ ((LENGTH+i.val)/2^h) ^^^ 1 ∧ ((LENGTH+i.val)/2^h) ^^^ 1 < 2^(25-h) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < LENGTH := i.isLt
  have half : (((LENGTH+i.val)/2^h) ^^^ 1) / 2 = ((LENGTH+i.val)/2^h) / 2 := by
    have := Nat.shiftRight_xor_distrib (a := (LENGTH+i.val)/2^h) (b := 1) (i := 1)
    simpa [Nat.shiftRight_eq_div_pow] using this
  have e24 : 2^(24-h) * 2^h = 16777216 := by
    rw [← Nat.pow_add,show 24-h+h = 24 by omega]
  have e25 : 2^(25-h) * 2^h = 33554432 := by
    rw [← Nat.pow_add,show 25-h+h = 25 by omega]
  have e23 : 2^(24-h) = 2 * 2^(23-h) := by
    rw [show 24-h = (23-h)+1 by omega,Nat.pow_succ]; ring
  have pos : 0 < 2^h := by positivity
  have xl : 2^(24-h) ≤ (LENGTH+i.val)/2^h := (Nat.le_div_iff_mul_le pos).2 (by rw [e24]; omega)
  have xu : (LENGTH+i.val)/2^h < 2^(25-h) := (Nat.div_lt_iff_lt_mul pos).2 (by rw [e25]; omega)
  refine ⟨by omega,Nat.xor_lt_two_pow xu (Nat.one_lt_two_pow (by omega))⟩

theorem index_val {code : List Instr} {h : BitVec 6} {m : Nat} {s : MachineState} (i : Index) {n : Nat}
    (idx : s.getReg .x19 = bv i.val) (hi : h.toNat ≤ 4)
    (width : n = 2^(5-h.toNat)) (hm : m = n-1) :
    (((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1).toNat =
      localIndex i h.toNat n := by
  have nb : n ≤ 64 := by rw [width]; exact Nat.pow_le_pow_right (by decide) (by omega : 5-h.toNat ≤ 6)
  have lt : i.val < 16777216 := i.isLt
  rw [hm,BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,idx,
    smallOff (by omega),bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
    Nat.shiftRight_eq_div_pow,width,Nat.and_two_pow_sub_one_eq_mod]
  unfold localIndex
  rfl

/-- The height-one locator, kept in `x27` below height six. -/
def KeyV (i : Index) (s : MachineState) : Prop := s.getReg .x27 = bv (1024+32*localIndex i 1 16)

/-- Chained start of the sibling subtree at height `h`, from the height-one locator. -/
theorem chain_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p L K C nn D w : Nat} (h : Nat)
    {code : List Instr} {l : List (Nat × Nat × Nat)}
    (cc : ChainCode code K D) (ln : code.length = L) (cov : covers p code = true)
    (lo : 2 ≤ h) (hi : h ≤ 4) (width : nn = 2^(5-h))
    (hidx : ∀ v : Nat, (v/2^1 % 16)/D = v/2^h % nn)
    (hK : 2^(h+4) = K) (KC : K = 64*C) (Cn : C*nn = 8)
    (mem1 : (1024+K*localIndex i h nn,2*(C*(((LENGTH+i.val)/2^h) ^^^ 1)),2*C) ∈ l) (room : 1536 ≤ w) :
    Stage lag lag o td (fun s => Built 0 td o i w l s ∧ KeyV i s) (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv (1024+K*localIndex i h nn) ∧
      HeapRow td o s (1024+K*localIndex i h nn)
        (2*(C*(((LENGTH+i.val)/2^h) ^^^ 1))) (2*C) ∧
      (1024+K*localIndex i h nn)%8=0 ∧ 1024+K*localIndex i h nn+64*C ≤ w) p (p+L) [] := by
  intro s b fs pc ⟨pre,key⟩ stored stream room'
  rw [List.append_nil] at room' ⊢
  obtain ⟨below,eq⟩ := local_address i (by omega) hi width
  have st := cc.stable s
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s code).mem z = s.mem z :=
    fun z _ => congrFun (cc.mem s) z
  have val := cc.val s (i.val/2^1 % 16) (by omega) key
  rw [hidx] at val
  obtain ⟨row1,ra,rb⟩ := pre.rows _ mem1
  dsimp only at row1 ra rb
  have wl := pre.lim
  set Lx := localIndex i h nn with hLx
  have vx : (seq s code).getReg .x10 = bv (1024+K*Lx) := val
  have sub := row1.keep ra (by omega) keep
  have c := stream.cursor
  have ts : StreamsL lag (seq s code) b fs :=
    stream.move room' (fun z _ => congrFun (cc.mem s) z)
      ⟨(cc.x15 s).trans c.fast,(cc.x22 s).trans c.slow,(cc.x23 s).trans c.used⟩ (cc.x24 s)
  have bound : 1024+K*Lx+64*C ≤ w := by omega
  apply (fixedStraight pc cov (cc.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,⟨⟨pre.move st keep,(cc.x27 s).trans key⟩,vx,sub,ra,bound⟩,
    ⟨st.rest,fun z _ hz => keep z hz⟩,ts⟩

/-- The same start when the variant already loaded the source address. -/
theorem given_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p K C nn w : Nat} (h : Nat)
    {l : List (Nat × Nat × Nat)}
    (mem1 : (1024+K*localIndex i h nn,2*(C*(((LENGTH+i.val)/2^h) ^^^ 1)),2*C) ∈ l) :
    Stage lag lag o td
      (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧ s.getReg .x10 = bv (1024+K*localIndex i h nn))
      (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv (1024+K*localIndex i h nn) ∧
      HeapRow td o s (1024+K*localIndex i h nn)
        (2*(C*(((LENGTH+i.val)/2^h) ^^^ 1))) (2*C) ∧
      (1024+K*localIndex i h nn)%8=0 ∧ 1024+K*localIndex i h nn+64*C ≤ w) p p [] := by
  intro s b fs pc ⟨⟨pre,key⟩,val⟩ stored stream room'
  rw [List.append_nil] at room' ⊢
  obtain ⟨row1,ra,rb⟩ := pre.rows _ mem1
  dsimp only at row1 ra rb
  have wl := pre.lim
  have bound : 1024+K*localIndex i h nn+64*C ≤ w := by omega
  have same : Stable s s :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply (fixedStraight (o := o) (code := []) pc rfl trivial).reaches.imp
  intro t ⟨pt,et⟩
  have es : t = s := et
  subst es
  exact ⟨pt,⟨⟨pre,key⟩,val,row1,ra,bound⟩,⟨same.rest,fun _ _ _ => rfl⟩,stream⟩

theorem Stage.at {l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q : MachineState → Prop} {p q p' q' : Nat}
    {l : Fields} (h : Stage l₁ l₂ o td P Q p q l) (hp : p = p') (hq : q = q') :
    Stage l₁ l₂ o td P Q p' q' l := by
  subst hp hq; exact h

/-- Start of a sibling subtree whose source address is a constant of the variant. -/
theorem const_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p w c y jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (cov : covers p (setX c) = true) (cl : c < 2048) (hy : y = c)
    (mem : (y,jj,cnt) ∈ l) :
    Stage lag lag o td (fun s => Built 0 td o i w l s ∧ KeyV i s) (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv y ∧ HeapRow td o s y jj cnt ∧ y%8=0 ∧ y+32*cnt ≤ w) p (p+1) [] := by
  intro s b fs pc ⟨pre,key⟩ stored stream room
  rw [List.append_nil] at room ⊢
  subst hy
  have ok : linearOK s (setX y) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have st : Stable s (seq s (setX y)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s (setX y)).mem z = s.mem z := fun _ _ => rfl
  have v : (seq s (setX y)).getReg .x10 = bv y := by
    change s.getReg .x0 + signExtend12 (BitVec.ofNat 12 y) = _
    rw [smallOff cl,show s.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  obtain ⟨row,al,bd⟩ := pre.rows _ mem
  have c' := stream.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨⟨pre.move st keep,(show (seq s (setX y)).getReg .x27 = s.getReg .x27 from rfl).trans key⟩,
    v,row.keep al (by have := pre.lim; omega) keep,al,bd⟩,
    ⟨st.rest,fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c'.fast,c'.slow,c'.used⟩

/-- Start of the sibling subtree at height `h`: its `2C` level-one nodes. -/
theorem start_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p L K C nn m w : Nat} (h : Nat) {hb : BitVec 6}
    {code : List Instr} {l : List (Nat × Nat × Nat)}
    (sc : StartCode code hb m) (hh : hb.toNat = h) (ln : code.length = L) (cov : covers p code = true)
    (lo : 2 ≤ h) (hi : h ≤ 4) (width : nn = 2^(5-h)) (hm : m = nn-1)
    (hK : 2^(h+4) = K) (KC : K = 64*C) (Cn : C*nn = 8)
    (mem1 : (2048,groupBase i 16,16) ∈ l) (room : 2560 ≤ w) :
    Stage lag lag o td (Built 2048 td o i w l) (fun s => Built 2048 td o i w l s ∧
      s.getReg .x10 = bv (2048+K*localIndex i h nn) ∧
      HeapRow td o s (2048+K*localIndex i h nn)
        (2*(C*(((LENGTH+i.val)/2^h) ^^^ 1))) (2*C) ∧
      (2048+K*localIndex i h nn)%8=0 ∧ 2048+K*localIndex i h nn+64*C ≤ w) p (p+L) [] := by
  subst hh
  intro s b fs pc pre stored stream room'
  rw [List.append_nil] at room' ⊢
  obtain ⟨below,eq⟩ := local_address i (by omega) hi width
  have st := sc.stable s
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s code).mem z = s.mem z :=
    fun z _ => congrFun (sc.mem s) z
  have val := sc.value s pre.ready.base
  rw [index_val (code := code) i pre.pick.idx hi width hm,hK] at val
  obtain ⟨row1,_,_⟩ := pre.rows _ mem1
  set Lx := localIndex i hb.toNat nn with hLx
  have m1 : C*(Lx+1) ≤ 8 := Cn ▸ Nat.mul_le_mul_left C (by omega : Lx+1 ≤ nn)
  have m2 : 2*C*Lx + 2*C = 2*(C*(Lx+1)) := by ring
  have m3 : K*Lx + 64*C = 32*(2*(C*(Lx+1))) := by rw [KC]; ring
  have m4 : K*Lx = 8*(8*C*Lx) := by rw [KC]; ring
  have sub := (row1.keep (by norm_num) (by norm_num) keep).sub (a := 2*C*Lx) (m := 2*C) (by omega)
  rw [show 2048+32*(2*C*Lx) = 2048+K*Lx by rw [KC]; ring,
    show groupBase i 16 + 2*C*Lx = 2*(C*(((LENGTH+i.val)/2^hb.toNat) ^^^ 1)) by
      rw [← eq]; unfold groupBase; rw [show (16:Nat) = 2*(C*nn) by omega]; ring] at sub
  have c := stream.cursor
  have ts : StreamsL lag (seq s code) b fs :=
    stream.move room' (fun z _ => congrFun (sc.mem s) z)
      ⟨(sc.x15 s).trans c.fast,(sc.x22 s).trans c.slow,(sc.x23 s).trans c.used⟩ (sc.x24 s)
  have bound : 2048+K*Lx+64*C ≤ w := by omega
  apply (fixedStraight pc cov (sc.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,⟨pre.move st keep,val,sub,by omega,bound⟩,⟨st.rest,fun z _ hz => keep z hz⟩,ts⟩

/-- One level of a subtree: `n+1` rows read from `x10`, written at the pointer `w`. -/
theorem level_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p n w x j jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (block : covers p (rowsU 64 1 n) = true)
    (hj : jj = 2*j) (hc : cnt = 2*(n+1)) (lim : w+32*(n+1) ≤ 8192)
    (lo : 524288 ≤ j) (hi : j+(n+1) ≤ LENGTH/2) :
    Stage lag lag o td (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧ s.getReg .x10 = bv x ∧ HeapRow td o s x jj cnt ∧
      x%8=0 ∧ x+64*(n+1) ≤ w)
      (fun s => Built 0 td o i (w+32*(n+1)) ((w,j,n+1)::l) s ∧ KeyV i s) p (p+4*n+3) [] := by
  intro s b fs pc pre stored stream room
  obtain ⟨⟨B,key⟩,hx,row,xa,xb⟩ := pre
  subst hj hc
  rw [List.append_nil] at room ⊢
  have ins := row.inputsS xa xb B.lim lo hi
  apply (rebuild_rowsU o td (by decide) (by decide) (by decide) (by decide) n block pc stream.cursor
    (row_any x w B.ready.tag hx B.ready.bytes B.ready.dst B.ready.kind) B.wa lim ins).reaches.imp
  rintro v ⟨pv,sv,dst,cur,cv,keep,out,-,kv⟩
  rw [show p+(3+1)*n+(2+1) = p+4*n+3 by ring] at pv
  have ch := B.pick
  refine ⟨pv,⟨⟨⟨ch.env.move sv.rest sv.x19,sv.x19.trans ch.idx⟩,B.ready.saved sv dst,?_,lim,
    by have := B.wa; omega⟩,kv.trans key⟩,⟨sv.rest,fun z lo _ => keep z (Or.inr (by omega))⟩,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with e | hr
    · subst e
      exact ⟨out,B.wa,le_refl _⟩
    · obtain ⟨a,al,c⟩ := B.rows r hr
      exact ⟨a.away al c B.lim keep,al,by omega⟩
  · exact stream.move room (fun z lo => keep z (Or.inr (by unfold proofBase at lo;omega))) cur cv

theorem cont_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p w k c y jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (cov : covers p (contJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k)) (hy : y+k = w)
    (mem : (y,jj,cnt) ∈ l) :
    Stage lag lag o td (fun s => Built 0 td o i w l s ∧ KeyV i s) (fun s => (Built 0 td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv y ∧ HeapRow td o s y jj cnt ∧ y%8=0 ∧ y+32*cnt ≤ w) p (p+1) [] := by
  intro s b fs pc ⟨pre,key⟩ stored stream room
  rw [List.append_nil] at room ⊢
  have ok : linearOK s (contJ c) := by
    simp only [contJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have st : Stable s (seq s (contJ c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s (contJ c)).mem z = s.mem z := fun _ _ => rfl
  have v : (seq s (contJ c)).getReg .x10 = bv y := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [pre.ready.dst,hc,← hy,back_off _ _ (by have := pre.lim; omega)]
  obtain ⟨row,al,bd⟩ := pre.rows _ mem
  have c' := stream.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨⟨pre.move st keep,(show (seq s (contJ c)).getReg .x27 = s.getReg .x27 from rfl).trans key⟩,
    v,row.keep al (by have := pre.lim; omega) keep,al,bd⟩,
    ⟨st.rest,fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c'.fast,c'.slow,c'.used⟩

/-- Two finished siblings written by the `x26`-addressed paired writers. -/
theorem sub_pairX (o : Oracle) (td : TD) (i : Index) {d p w c1 c2 y1 y2 : Nat}
    {hA hB : Nat} {l : List (Nat × Nat × Nat)}
    (code1 : covers p (fieldAX c1 d 48) = true) (code2 : covers (p+16) (fieldBX c2 (d+24) 48) = true)
    (bd : p+32 ≤ 4937) (dal : d%8=0) (ds : d+48 < 2048) (e1 : 2048+c1 = y1) (e2 : 2048+c2 = y2)
    (hc1 : c1+24 < 2048) (hc2 : c2+24 < 2048) (ca1 : c1%8=0) (ca2 : c2%8=0)
    (loA : 2 ≤ hA) (hiA : hA ≤ 5) (loB : 2 ≤ hB) (hiB : hB ≤ 5)
    (m1 : (y1,((LENGTH+i.val)/2^hA) ^^^ 1,1) ∈ l)
    (m2 : (y2,((LENGTH+i.val)/2^hB) ^^^ 1,1) ∈ l) :
    Stage d (d+48) o td (Built 2048 td o i w l) (Built 2048 td o i w l) p (p+32)
      [sibling td o i hA, sibling td o i hB] := by
  intro s b fs pc pre stored stream room
  have w1 : levelWidth hA = 192+48 := by
    simp [levelWidth,hiA,show ¬ hA ≤ 1 by omega]
  have w2 : levelWidth hB = 192+48 := by
    simp [levelWidth,hiB,show ¬ hB ≤ 1 by omega]
  have top1 := local_top o td i loA hiA
  have top2 := local_top o td i loB hiB
  simp only [sibling,w1,w2,ite_eq_right (by omega : hA ≠ 0),
    ite_eq_right (by omega : hB ≠ 0)] at room ⊢
  rw [show ∀ (x y : Nat × Digest), fs ++ [x,y] = (fs ++ [x]) ++ [y] from fun _ _ => by simp] at room ⊢
  obtain ⟨r1,a1,b1⟩ := pre.rows _ m1
  dsimp only at r1 a1 b1
  have read1 : readBuffer s y1 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hA) ^^^ 1) := by
    have := r1 0 (by norm_num)
    simpa using this
  refine (emitAX o pc code1 (by omega) dal (by omega) (by decide) (by decide) pre.ready.bytes stream room.left
    pre.ready.base e1 hc1 ca1 a1 (by unfold proofBase;have := pre.lim;omega) read1 top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  have bv' : Built 2048 td o i w l v := pre.move sv keep1
  obtain ⟨r2,a2,b2⟩ := bv'.rows _ m2
  dsimp only at r2 a2 b2
  have read2 : readBuffer v y2 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB) ^^^ 1) := by
    have := r2 0 (by norm_num)
    simpa using this
  apply (emitBX o pv code2 (by omega) (by omega) (by omega) (by decide) (by decide) bv'.ready.bytes wv room
    bv'.ready.base e2 hc2 ca2 a2 (by unfold proofBase;have := pre.lim;omega) read2 top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show p+16+16 = p+32 by omega] at pz
  refine ⟨pz,bv'.move sz keep2,
    ⟨sv.rest.trans sz.rest,fun q lo hi => (keep2 q hi).trans (keep1 q hi)⟩,wz⟩

end C20B
