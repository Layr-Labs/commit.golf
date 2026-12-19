import CommitGolfCandidate.C19B.OpenSub
import CommitGolfCandidate.C19B.OpenFirst
import CommitGolfCandidate.C19B.OpenFieldX

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Chained subtree starts. The height-one locator `x27 = 2048 + 32·L` (with
`L = ((i >> 1) & 31) ^ 1`) is kept through every unrolled row, and the start of the
sibling subtree at height `h` is `2048 + 2^(h+4)·(((i >> h) & (2^(6-h)-1)) ^ 1)`:
clear bits `5..h+3` of `x27` and flip bit `h+4`, two instructions
`andi x10,x27,M; xori x10,x10,2^(h+4)`. -/

def chainH (m c : Nat) : List Instr :=
  [.ANDI .x10 .x27 (BitVec.ofNat 12 m), .XORI .x10 .x10 (BitVec.ofNat 12 c)]

theorem chainBits2 : ∀ a : Fin 32, (bv (2048+32*(a.val ^^^ 1)) &&& signExtend12 (BitVec.ofNat 12 4063)) ^^^
    signExtend12 (BitVec.ofNat 12 64) = bv (2048+64*((a.val/2) ^^^ 1)) := by decide
theorem chainBits3 : ∀ a : Fin 32, (bv (2048+32*(a.val ^^^ 1)) &&& signExtend12 (BitVec.ofNat 12 3999)) ^^^
    signExtend12 (BitVec.ofNat 12 128) = bv (2048+128*((a.val/4) ^^^ 1)) := by decide
theorem chainBits4 : ∀ a : Fin 32, (bv (2048+32*(a.val ^^^ 1)) &&& signExtend12 (BitVec.ofNat 12 3871)) ^^^
    signExtend12 (BitVec.ofNat 12 256) = bv (2048+256*((a.val/8) ^^^ 1)) := by decide
theorem chainBits5 : ∀ a : Fin 32, (bv (2048+32*(a.val ^^^ 1)) &&& signExtend12 (BitVec.ofNat 12 3615)) ^^^
    signExtend12 (BitVec.ofNat 12 512) = bv (2048+512*((a.val/16) ^^^ 1)) := by decide

/-- What a chained start does: only `x10` changes, to the subtree start. -/
structure ChainCode (code : List Instr) (K D : Nat) : Prop where
  ok : ∀ s, linearOK s code
  stable : ∀ s, Stable s (seq s code)
  mem : ∀ s, (seq s code).mem = s.mem
  x15 : ∀ s, (seq s code).getReg .x15 = s.getReg .x15
  x22 : ∀ s, (seq s code).getReg .x22 = s.getReg .x22
  x23 : ∀ s, (seq s code).getReg .x23 = s.getReg .x23
  x24 : ∀ s, (seq s code).getReg .x24 = s.getReg .x24
  x27 : ∀ s, (seq s code).getReg .x27 = s.getReg .x27
  val : ∀ s a, a < 32 → s.getReg .x27 = bv (2048+32*(a ^^^ 1)) →
    (seq s code).getReg .x10 = bv (2048+K*((a/D) ^^^ 1))

theorem chainH_code {m c K D : Nat}
    (bits : ∀ a : Fin 32, (bv (2048+32*(a.val ^^^ 1)) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^
      signExtend12 (BitVec.ofNat 12 c) = bv (2048+K*((a.val/D) ^^^ 1))) :
    ChainCode (chainH m c) K D := by
  refine ⟨fun s => ?_,fun s => ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun s a ha h => ?_⟩
  · simp only [chainH,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  · change (s.getReg .x27 &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 (BitVec.ofNat 12 c) = _
    rw [h]; exact bits ⟨a,ha⟩

theorem chain2 : ChainCode (chainH 4063 64) 64 2 := chainH_code chainBits2
theorem chain3 : ChainCode (chainH 3999 128) 128 4 := chainH_code chainBits3
theorem chain4 : ChainCode (chainH 3871 256) 256 8 := chainH_code chainBits4
theorem chain5 : ChainCode (chainH 3615 512) 512 16 := chainH_code chainBits5

def SrcK (w : Nat) (s : MachineState) : Prop := Src w s ∧ Keyed s

theorem Piece.pre {P P' Q : MachineState → Prop} {p q bytes bits cost calls : Nat}
    (h : Piece P Q p q bytes bits cost calls) (f : ∀ s, P' s → P s) :
    Piece P' Q p q bytes bits cost calls := by
  intro s a b u pc g cur hu aw bw
  exact h pc (f s g) cur hu aw bw

theorem chainP {code : List Instr} {K D p w : Nat} (cc : ChainCode code K D)
    (ln : code.length = 2) (pr : price code = 2) (cov : covers p code = true)
    (bnd : ∀ a : Fin 32, 2048+K*((a.val/D) ^^^ 1) ≤ 8192) (ka : K%8=0) :
    Piece (ReadyK w) (SrcK w) p (p+2) 0 0 2 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  obtain ⟨r,c,hc,key⟩ := g
  have run := straight pc cov (cc.ok s)
  rw [pr] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  have st := cc.stable s
  have bd := bnd ⟨c,hc⟩
  dsimp only at bd
  refine ⟨pt,⟨⟨r.saved st.save (st.x12.trans r.dst),2048+K*((c/D) ^^^ 1),cc.val s c hc key,
    by rw [Nat.add_mod,Nat.mul_mod,ka];simp,bd⟩,c,hc,(cc.x27 s).trans key⟩,st.rest,?_⟩
  exact ⟨(cc.x15 s).trans cur.fast,(cc.x22 s).trans cur.slow,(cc.x23 s).trans cur.used⟩

theorem levelPK {p n w : Nat} (block : covers p (rowsU 64 1 n) = true)
    (wa : w%8=0) (lim : w+32*(n+1) ≤ 8192) :
    Piece (SrcK w) (ReadyK (w+32*(n+1))) p (p+4*n+3) 0 0 (11*n+10) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  obtain ⟨⟨r,x,hx,xa,xb⟩,c,hc,key⟩ := g
  have built := rebuildU (by decide) (by decide) (by decide) n block pc cur
    (row_any x w r.tag hx r.bytes r.dst r.kind) xa wa (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+(3+1)*n+(2+1) = p+4*n+3 by ring] at built
  apply built.imp
  rintro t ⟨pt,st,dst,ct,-,kt⟩
  exact ⟨pt,⟨r.saved st dst,c,hc,kt.trans key⟩,st.rest,ct⟩

theorem contPK {p w k c : Nat} (cov : covers p (contJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k))
    (le : k ≤ w) (ka : k%8=0) (wa : w%8=0) (lim : w ≤ 8192) :
    Piece (ReadyK w) (SrcK w) p (p+1) 0 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  obtain ⟨g,c',hc',key⟩ := g
  have ok : linearOK s (contJ c) := by
    simp only [contJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov ok
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (contJ c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have v : (seq s (contJ c)).getReg .x10 = bv (w-k) := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [g.dst,hc,show w = (w-k)+k by omega,back_off _ _ (by omega),Nat.add_sub_cancel]
  exact ⟨pt,⟨⟨g.saved st.save (st.x12.trans g.dst),w-k,v,by omega,by omega⟩,c',hc',key⟩,st.rest,
    cur.fast,cur.slow,cur.used⟩

/-- Two finished siblings at fixed offsets from the level-one base, written by the
`x26`-addressed paired writers (no pointer setters). -/
theorem subPairPX {p w c1 c2 : Nat}
    (code1 : covers p (fieldAX c1 48) = true) (code2 : covers (p+17) (fieldBX c2 48) = true)
    (bd : p+34 ≤ 4919) (hc1 : c1+24 < 2048) (hc2 : c2+24 < 2048) (a1 : c1%8=0) (a2 : c2%8=0) :
    Piece (Ready 2048 w) (Ready 2048 w) p (p+34) 48 (48+48) 24 0 := by
  intro s a b u pc g cur hu aw bw
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show 24+5*((u+(48+48))/64) = (12+5*((u+48)/64))+(12+5*(((u+48)%64+48)/64)) by omega]
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (field_stepAX pc code1 (by omega) hu (by decide) g.bytes cur g.base hc1 a1 aw.front bw.front
    ⟨by omega,by omega⟩).bind (a := 12+5*(((u+48)%64+48)/64)) (b := 0) ?_
  rintro v ⟨pv,sv,cv⟩
  have gv : Ready 2048 w v := g.saved sv.save (sv.x12.trans g.dst)
  apply (field_stepBX pv code2 (by omega) (by omega) (by decide) gv.bytes cv gv.base hc2 a2
    (aw.next 24 24 (by omega) (by decide)).front bw1 ⟨by omega,by omega⟩).imp
  rintro r ⟨pr,sr,cr⟩
  rw [show p+17+17 = p+34 by omega] at pr
  have str := sv.trans sr
  refine ⟨pr,g.saved str.save (str.x12.trans g.dst),str.rest,?_⟩
  rw [show a+48 = a+24+24 by omega, ← rem,
    show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega]
  exact cr


theorem subPairPXD {d p w c1 c2 : Nat}
    (code1 : covers p (fieldAXD d c1 48) = true)
    (code2 : covers (p+16) (fieldBXD (d+24) c2 48) = true)
    (bd : p+32 ≤ 4919) (hd : d+40 < 2048) (dal : d%8=0)
    (hc1 : c1+24 < 2048) (hc2 : c2+24 < 2048) (ca1 : c1%8=0) (ca2 : c2%8=0) :
    PieceD d (Ready 2048 w) (Ready 2048 w) p (p+32) 48 (48+48) 22 0 := by
  intro s a0 b u pc g f0 cur hu aw bw
  have sum : (u+48)/64 + ((u+48)%64+48)/64 = (u+(48+48))/64 := by omega
  have rem : ((u+48)%64+48)%64 = (u+(48+48))%64 := by omega
  rw [show 22+5*((u+(48+48))/64) = (11+5*((u+48)/64))+(11+5*(((u+48)%64+48)/64)) by omega]
  have bw1 : Window (b+8*((u+48)/64)) :=
    (bw.next (8*((u+48)/64)) (8*(((u+48)%64+48)/64)) (by omega) (by omega)).front
  refine (field_stepAXD pc code1 (by omega) hu (by decide) g.bytes f0 cur g.base
    (by omega) dal hc1 ca1 ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩ bw.front ⟨by omega,by omega⟩).bind
    (a := 11+5*(((u+48)%64+48)/64)) (b := 0) ?_
  rintro v ⟨pv,sv,fv,cv⟩
  have gv : Ready 2048 w v := g.saved sv.save (sv.x12.trans g.dst)
  apply (field_stepBXD pv code2 (by omega) (by omega) (by decide) gv.bytes fv cv gv.base
    (by omega) (by omega) hc2 ca2 ⟨aw.1,by have := aw.2.1;omega,aw.2.2⟩ bw1 ⟨by omega,by omega⟩).imp
  rintro r ⟨pr,sr,fr,cr⟩
  rw [show p+16+16 = p+32 by omega] at pr
  have str := sv.trans sr
  refine ⟨pr, g.saved str.save (str.x12.trans g.dst), str.rest, fr, ?_⟩
  rw [show d+48 = d+24+24 by omega, ← rem,
      show b+8*((u+(48+48))/64) = b+8*((u+48)/64)+8*(((u+48)%64+48)/64) by omega]
  exact cr

end C19B.Op
