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

/-! Sibling subtrees (value side). Every sibling at heights two to five is rebuilt from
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

structure Built (td : TD) (o : Oracle) (i : Index) (w : Nat) (l : List (Nat × Nat × Nat))
    (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready 2048 w s
  rows : Rows td o s w l
  lim : w ≤ 8192
  wa : w%8=0

theorem Built.move {td : TD} {o : Oracle} {i : Index} {w : Nat} {l : List (Nat × Nat × Nat)}
    {s v : MachineState} (h : Built td o i w l s) (st : Stable s v)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : Built td o i w l v := by
  refine ⟨h.pick.stable st,h.ready.saved st.save (st.x12.trans h.ready.dst),fun r hr => ?_,h.lim,h.wa⟩
  obtain ⟨a,b,c⟩ := h.rows r hr
  exact ⟨a.keep b (by have := h.lim; omega) keep,b,c⟩

theorem Stage.mono {o : Oracle} {td : TD} {P Q P' Q' : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : Stage o td P Q p q l) (f : ∀ s, P' s → P s) (g : ∀ s, Q s → Q' s) :
    Stage o td P' Q' p q l := by
  intro s b fs pc pre stored stream room
  apply (h pc (f s pre) stored stream room).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,g t qt,fr,wt⟩

theorem built_entry {td : TD} {o : Oracle} {i : Index} {s : MachineState}
    (h : Layer td o i 2048 32 s) : Built td o i 3072 [(2048,groupBase i 32,32)] s := by
  refine ⟨h.pick,h.ready,?_,by decide,by decide⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨h.row,by norm_num,by norm_num⟩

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
    (idx : s.getReg .x19 = bv i.val) (hi : h.toNat ≤ 5)
    (width : n = 2^(6-h.toNat)) (hm : m = n-1) :
    (((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1).toNat =
      localIndex i h.toNat n := by
  have nb : n ≤ 64 := by rw [width]; exact Nat.pow_le_pow_right (by decide) (by omega : 6-h.toNat ≤ 6)
  have lt : i.val < 16777216 := i.isLt
  rw [hm,BitVec.toNat_xor,BitVec.toNat_and,BitVec.toNat_ushiftRight,idx,
    smallOff (by omega),bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.val < 2^64),Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
    Nat.shiftRight_eq_div_pow,width,Nat.and_two_pow_sub_one_eq_mod]
  unfold localIndex
  rfl

/-- The height-one locator, kept in `x27` below height six. -/
def KeyV (i : Index) (s : MachineState) : Prop := s.getReg .x27 = bv (2048+32*localIndex i 1 32)

/-- Chained start of the sibling subtree at height `h`, from the height-one locator. -/
theorem chain_stage (o : Oracle) (td : TD) (i : Index) {p L K C nn D w : Nat} (h : Nat)
    {code : List Instr} {l : List (Nat × Nat × Nat)}
    (cc : ChainCode code K D) (ln : code.length = L) (cov : covers p code = true)
    (lo : 2 ≤ h) (hi : h ≤ 5) (width : nn = 2^(6-h))
    (hidx : ∀ v : Nat, (v/2^1 % 32)/D = v/2^h % nn)
    (hK : 2^(h+4) = K) (KC : K = 64*C) (Cn : C*nn = 16)
    (mem1 : (2048,groupBase i 32,32) ∈ l) (room : 3072 ≤ w) :
    Stage o td (fun s => Built td o i w l s ∧ KeyV i s) (fun s => (Built td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv (2048+K*localIndex i h nn) ∧
      HeapRow td o s (2048+K*localIndex i h nn)
        (2*(C*(((LENGTH+i.val)/2^h) ^^^ 1))) (2*C) ∧
      (2048+K*localIndex i h nn)%8=0 ∧ 2048+K*localIndex i h nn+64*C ≤ w) p (p+L) [] := by
  intro s b fs pc ⟨pre,key⟩ stored stream room'
  rw [List.append_nil] at room' ⊢
  obtain ⟨below,eq⟩ := local_address i (by omega) hi width
  have st := cc.stable s
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s code).mem z = s.mem z :=
    fun z _ => congrFun (cc.mem s) z
  have val := cc.val s (i.val/2^1 % 32) (Nat.mod_lt _ (by decide)) key
  rw [hidx] at val
  obtain ⟨row1,_,_⟩ := pre.rows _ mem1
  set Lx := localIndex i h nn with hLx
  have vx : (seq s code).getReg .x10 = bv (2048+K*Lx) := val
  have m1 : C*(Lx+1) ≤ 16 := Cn ▸ Nat.mul_le_mul_left C (by omega : Lx+1 ≤ nn)
  have m2 : 2*C*Lx + 2*C = 2*(C*(Lx+1)) := by ring
  have m3 : K*Lx + 64*C = 32*(2*(C*(Lx+1))) := by rw [KC]; ring
  have m4 : K*Lx = 8*(8*C*Lx) := by rw [KC]; ring
  have sub := (row1.keep (by norm_num) (by norm_num) keep).sub (a := 2*C*Lx) (m := 2*C) (by omega)
  rw [show 2048+32*(2*C*Lx) = 2048+K*Lx by rw [KC]; ring,
    show groupBase i 32 + 2*C*Lx = 2*(C*(((LENGTH+i.val)/2^h) ^^^ 1)) by
      rw [← eq]; unfold groupBase; rw [show (32:Nat) = 2*(C*nn) by omega]; ring] at sub
  have c := stream.cursor
  have ts : Streams (seq s code) b fs :=
    stream.move room' (fun z _ => congrFun (cc.mem s) z)
      ⟨(cc.x15 s).trans c.fast,(cc.x22 s).trans c.slow,(cc.x23 s).trans c.used⟩ (cc.x24 s)
  have bound : 2048+K*Lx+64*C ≤ w := by omega
  apply (fixedStraight pc cov (cc.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,⟨⟨pre.move st keep,(cc.x27 s).trans key⟩,vx,sub,by omega,bound⟩,
    ⟨st.rest,fun z _ hz => keep z hz⟩,ts⟩

/-- Start of the sibling subtree at height `h`: its `2C` level-one nodes. -/
theorem start_stage (o : Oracle) (td : TD) (i : Index) {p L K C nn m w : Nat} (h : Nat) {hb : BitVec 6}
    {code : List Instr} {l : List (Nat × Nat × Nat)}
    (sc : StartCode code hb m) (hh : hb.toNat = h) (ln : code.length = L) (cov : covers p code = true)
    (lo : 2 ≤ h) (hi : h ≤ 5) (width : nn = 2^(6-h)) (hm : m = nn-1)
    (hK : 2^(h+4) = K) (KC : K = 64*C) (Cn : C*nn = 16)
    (mem1 : (2048,groupBase i 32,32) ∈ l) (room : 3072 ≤ w) :
    Stage o td (Built td o i w l) (fun s => Built td o i w l s ∧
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
  have m1 : C*(Lx+1) ≤ 16 := Cn ▸ Nat.mul_le_mul_left C (by omega : Lx+1 ≤ nn)
  have m2 : 2*C*Lx + 2*C = 2*(C*(Lx+1)) := by ring
  have m3 : K*Lx + 64*C = 32*(2*(C*(Lx+1))) := by rw [KC]; ring
  have m4 : K*Lx = 8*(8*C*Lx) := by rw [KC]; ring
  have sub := (row1.keep (by norm_num) (by norm_num) keep).sub (a := 2*C*Lx) (m := 2*C) (by omega)
  rw [show 2048+32*(2*C*Lx) = 2048+K*Lx by rw [KC]; ring,
    show groupBase i 32 + 2*C*Lx = 2*(C*(((LENGTH+i.val)/2^hb.toNat) ^^^ 1)) by
      rw [← eq]; unfold groupBase; rw [show (32:Nat) = 2*(C*nn) by omega]; ring] at sub
  have c := stream.cursor
  have ts : Streams (seq s code) b fs :=
    stream.move room' (fun z _ => congrFun (sc.mem s) z)
      ⟨(sc.x15 s).trans c.fast,(sc.x22 s).trans c.slow,(sc.x23 s).trans c.used⟩ (sc.x24 s)
  have bound : 2048+K*Lx+64*C ≤ w := by omega
  apply (fixedStraight pc cov (sc.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  exact ⟨pt,⟨pre.move st keep,val,sub,by omega,bound⟩,⟨st.rest,fun z _ hz => keep z hz⟩,ts⟩

/-- One level of a subtree: `n+1` rows read from `x10`, written at the pointer `w`. -/
theorem level_stage (o : Oracle) (td : TD) (i : Index) {p n w x j jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (block : covers p (rowsU 64 1 n) = true)
    (hj : jj = 2*j) (hc : cnt = 2*(n+1)) (lim : w+32*(n+1) ≤ 8192)
    (lo : 524288 ≤ j) (hi : j+(n+1) ≤ LENGTH/2) :
    Stage o td (fun s => (Built td o i w l s ∧ KeyV i s) ∧ s.getReg .x10 = bv x ∧ HeapRow td o s x jj cnt ∧
      x%8=0 ∧ x+64*(n+1) ≤ w)
      (fun s => Built td o i (w+32*(n+1)) ((w,j,n+1)::l) s ∧ KeyV i s) p (p+4*n+3) [] := by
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

theorem cont_stage (o : Oracle) (td : TD) (i : Index) {p w k c y jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (cov : covers p (contJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k)) (hy : y+k = w)
    (mem : (y,jj,cnt) ∈ l) :
    Stage o td (fun s => Built td o i w l s ∧ KeyV i s) (fun s => (Built td o i w l s ∧ KeyV i s) ∧
      s.getReg .x10 = bv y ∧ HeapRow td o s y jj cnt ∧ y%8=0 ∧ y+32*cnt ≤ w) p (p+1) [] := by
  intro s b fs pc ⟨pre,key⟩ stored stream room
  rw [List.append_nil] at room ⊢
  have ok : linearOK s (contJ c) := by
    simp only [contJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have st : Stable s (seq s (contJ c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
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

theorem shadow_set {s : MachineState} {b c : Nat} {fs : Fields}
    (w : Streams (shadow s) b fs) : Streams (shadow (seq s (setJ c))) b fs := by
  let t := seq s (setJ c)
  have cc := w.cursor
  have e (r : Reg) (hr : Reg.x23 ≠ r) (k : t.getReg r = s.getReg r) :
      (shadow t).getReg r = (shadow s).getReg r := by
    rw [shadow_reg t hr,shadow_reg s hr]; exact k
  exact ⟨w.fast,w.slow,by rw [e .x24 (by decide) rfl]; exact w.carry,
    (e .x15 (by decide) rfl).trans cc.fast,(e .x22 (by decide) rfl).trans cc.slow,
    ((shadow_x23 t).trans ((show t.getReg .x2 = s.getReg .x2 from rfl).trans
      (shadow_x23 s).symm)).trans cc.used⟩

/-- Two finished siblings written by the paired writers. -/
theorem sub_pair (o : Oracle) (td : TD) (i : Index) {p w k1 k2 c1 c2 y1 y2 : Nat}
    {hA hB : Nat} {l : List (Nat × Nat × Nat)}
    (set1 : covers p (setJ c1) = true) (code1 : covers (p+1) (fieldA 48) = true)
    (set2 : covers (p+18) (setJ c2) = true) (code2 : covers (p+19) (fieldB 48) = true)
    (bd : p+36 ≤ 4919)
    (h1 : signExtend12 (BitVec.ofNat 12 c1) = BitVec.ofNat 64 (2^64-k1))
    (h2 : signExtend12 (BitVec.ofNat 12 c2) = BitVec.ofNat 64 (2^64-k2))
    (e1 : y1+k1 = w) (e2 : y2+k2 = w)
    (loA : 2 ≤ hA) (hiA : hA ≤ 5) (loB : 2 ≤ hB) (hiB : hB ≤ 5)
    (m1 : (y1,((LENGTH+i.val)/2^hA) ^^^ 1,1) ∈ l)
    (m2 : (y2,((LENGTH+i.val)/2^hB) ^^^ 1,1) ∈ l) :
    Stage o td (Built td o i w l) (Built td o i w l) p (p+36)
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
  have ok1 : linearOK s (setJ c1) := by
    simp only [setJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t := seq s (setJ c1)
  have st : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr1 : t.getReg .x27 = bv y1 := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c1) = _
    rw [pre.ready.dst,h1,← e1,back_off _ _ (by have := pre.lim; omega)]
  obtain ⟨r1,a1,b1⟩ := pre.rows _ m1
  dsimp only at r1 a1 b1
  have read1 : readBuffer t y1 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hA) ^^^ 1) := by
    have := (r1.keep a1 (by have := pre.lim; omega) (v := t) (fun _ _ => rfl)) 0 (by norm_num)
    simpa using this
  have c := stream.cursor
  have ts : Streams t b fs := ⟨stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  refine (fixedStraight pc set1 ok1).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  replace pt : At (p+1) t := pt
  refine (emitA o pt code1 (by omega) (by decide) (by decide) (st.x11.trans pre.ready.bytes) ts room.left ptr1
    a1 (by unfold proofBase;have := pre.lim;omega) read1 top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  rw [show p+1+17 = p+18 by omega] at pv
  have sv' := st.trans sv
  have memv : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z :=
    fun z hz => (keep1 z hz).trans rfl
  have bv' : Built td o i w l v := pre.move sv' memv
  have ok2 : linearOK v (setJ c2) := by
    simp only [setJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  let t2 := seq v (setJ c2)
  have st2 : Stable v t2 := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr2 : t2.getReg .x27 = bv y2 := by
    change v.getReg .x12 + signExtend12 (BitVec.ofNat 12 c2) = _
    rw [bv'.ready.dst,h2,← e2,back_off _ _ (by have := pre.lim; omega)]
  obtain ⟨r2,a2,b2⟩ := bv'.rows _ m2
  dsimp only at r2 a2 b2
  have read2 : readBuffer t2 y2 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB) ^^^ 1) := by
    have := (r2.keep a2 (by have := pre.lim; omega) (v := t2) (fun _ _ => rfl)) 0 (by norm_num)
    simpa using this
  refine (fixedStraight pv set2 ok2).reaches.bind ?_
  rintro _ ⟨pt2,rfl⟩
  replace pt2 : At (p+18+1) t2 := pt2
  rw [show p+18+1 = p+19 by omega] at pt2
  apply (emitB o pt2 code2 (by omega) (by decide) (by decide) (st2.x11.trans bv'.ready.bytes)
    (shadow_set wv) room ptr2 a2 (by unfold proofBase;have := pre.lim;omega) read2 top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show p+19+17 = p+36 by omega] at pz
  have memz : ∀ q : Word, q.toNat < proofBase → z.mem q = v.mem q :=
    fun q hq => (keep2 q hq).trans rfl
  refine ⟨pz,bv'.move (st2.trans sz) memz,
    ⟨sv'.rest.trans (st2.trans sz).rest,fun q lo hi => (memz q hi).trans (memv q hi)⟩,wz⟩

/-- Two finished siblings written by the `x26`-addressed paired writers. -/
theorem sub_pairX (o : Oracle) (td : TD) (i : Index) {p w c1 c2 y1 y2 : Nat}
    {hA hB : Nat} {l : List (Nat × Nat × Nat)}
    (code1 : covers p (fieldAX c1 48) = true) (code2 : covers (p+17) (fieldBX c2 48) = true)
    (bd : p+34 ≤ 4919) (e1 : 2048+c1 = y1) (e2 : 2048+c2 = y2)
    (hc1 : c1+24 < 2048) (hc2 : c2+24 < 2048) (ca1 : c1%8=0) (ca2 : c2%8=0)
    (loA : 2 ≤ hA) (hiA : hA ≤ 5) (loB : 2 ≤ hB) (hiB : hB ≤ 5)
    (m1 : (y1,((LENGTH+i.val)/2^hA) ^^^ 1,1) ∈ l)
    (m2 : (y2,((LENGTH+i.val)/2^hB) ^^^ 1,1) ∈ l) :
    Stage o td (Built td o i w l) (Built td o i w l) p (p+34)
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
  refine (emitAX o pc code1 (by omega) (by decide) (by decide) pre.ready.bytes stream room.left
    pre.ready.base e1 hc1 ca1 a1 (by unfold proofBase;have := pre.lim;omega) read1 top1).bind ?_
  rintro v ⟨pv,sv,wv,keep1⟩
  have bv' : Built td o i w l v := pre.move sv keep1
  obtain ⟨r2,a2,b2⟩ := bv'.rows _ m2
  dsimp only at r2 a2 b2
  have read2 : readBuffer v y2 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB) ^^^ 1) := by
    have := r2 0 (by norm_num)
    simpa using this
  apply (emitBX o pv code2 (by omega) (by decide) (by decide) bv'.ready.bytes wv room
    bv'.ready.base e2 hc2 ca2 a2 (by unfold proofBase;have := pre.lim;omega) read2 top2).imp
  rintro z ⟨pz,sz,wz,keep2⟩
  rw [show p+17+17 = p+34 by omega] at pz
  refine ⟨pz,bv'.move sz keep2,
    ⟨sv.rest.trans sz.rest,fun q lo hi => (keep2 q hi).trans (keep1 q hi)⟩,wz⟩


theorem sub_pairXD (o : Oracle) (td : TD) (i : Index) {d p w c1 c2 y1 y2 : Nat}
    {hA hB : Nat} {l : List (Nat × Nat × Nat)}
    (code1 : covers p (fieldAXD d c1 48) = true) (code2 : covers (p+16) (fieldBXD (d+24) c2 48) = true)
    (bd : p+32 ≤ 4919) (hd : d+40 < 2048) (dal : d%8=0)
    (e1 : 2048+c1 = y1) (e2 : 2048+c2 = y2)
    (hc1 : c1+24 < 2048) (hc2 : c2+24 < 2048) (ca1 : c1%8=0) (ca2 : c2%8=0)
    (loA : 2 ≤ hA) (hiA : hA ≤ 5) (loB : 2 ≤ hB) (hiB : hB ≤ 5)
    (m1 : (y1,((LENGTH+i.val)/2^hA) ^^^ 1,1) ∈ l)
    (m2 : (y2,((LENGTH+i.val)/2^hB) ^^^ 1,1) ∈ l) :
    StageD d o td (Built td o i w l) (Built td o i w l) p (p+32)
      [sibling td o i hA, sibling td o i hB] := by
  intro s a0 b fs pc pre stored f0 hlo ha0 stream room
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
  refine (emitAXD o pc code1 (by omega) (by omega) dal (by decide) (by decide) pre.ready.bytes
    f0 hlo ha0 stream room.left pre.ready.base e1 hc1 ca1 a1
    (by unfold proofBase;have := pre.lim;omega) read1 top1).bind ?_
  rintro v ⟨pv,sv,fv,wv,keep1⟩
  have bv' : Built td o i w l v := pre.move sv keep1
  obtain ⟨r2,a2,b2⟩ := bv'.rows _ m2
  dsimp only at r2 a2 b2
  have read2 : readBuffer v y2 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB) ^^^ 1) := by
    have := r2 0 (by norm_num)
    simpa using this
  have ha1 : a0 + (d + 24) = cursorAt proofBase (fastBits (fs ++ [(192+48, nodes (sparse td) o.compression (((LENGTH+i.val)/2^hA) ^^^ 1))])) := by
    change a0 + (d + 24) = fastEnd (fs ++ [(192+48, _)])
    rw [fastEnd_append]; simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  apply (emitBXD o pv code2 (by omega) (by omega) (by omega) (by decide) (by decide) bv'.ready.bytes
    fv hlo ha1 wv room bv'.ready.base e2 hc2 ca2 a2
    (by unfold proofBase;have := pre.lim;omega) read2 top2).imp
  rintro z ⟨pz,sz,fz,wz,keep2⟩
  rw [show p+16+16 = p+32 by omega] at pz
  have hw48 : d + 8 * widths (· / 64)
      [(192+48, nodes (sparse td) o.compression (((LENGTH+i.val)/2^hA) ^^^ 1)),
       (192+48, nodes (sparse td) o.compression (((LENGTH+i.val)/2^hB) ^^^ 1))] = (d + 24) + 24 := by
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  rw [hw48]
  exact ⟨pz, bv'.move sz keep2,
    ⟨sv.rest.trans sz.rest, fun q lo hi => (keep2 q hi).trans (keep1 q hi)⟩, fz, wz⟩

end C20B
