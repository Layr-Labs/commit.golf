import CommitGolfCandidate.C19B.OpenLower
import CommitGolfCandidate.C19B.OpenFieldAB

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Sibling subtrees. Below height six only the siblings are emitted, so the opening
rebuilds each sibling at height `h` (2..5) from its own `2^(h-1)` level-one nodes instead of
rebuilding whole levels: 26 compressions instead of 30, and no sibling locators, since every
sibling ends at a fixed scratch address. `x26` stays at the level-one base 2048 throughout.

A subtree starts at `2048 + 2^(h+4)·(((i >> h) & (2^(6-h)-1)) ^ 1)`, computed as
`slli x1,x19,4; andi x1,x1,M; xori x1,x1,C; add x10,x26,x1`. Each further level reads the
row just written: `addi x10,x12,-64k`. -/

def startH (mm c : Nat) : List Instr :=
  [.SLLI .x1 .x19 4, .ANDI .x1 .x1 (BitVec.ofNat 12 mm), .XORI .x1 .x1 (BitVec.ofNat 12 c), .ADD .x10 .x26 .x1]

def contJ (c : Nat) : List Instr := [.ADDI .x10 .x12 (BitVec.ofNat 12 c)]
def setJ (c : Nat) : List Instr := [.ADDI .x27 .x12 (BitVec.ofNat 12 c)]

section bits
set_option maxRecDepth 65536
private theorem se (n : Nat) (h : n < 2048) : signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [smallOff h]

theorem sbits2 (x : Word) : ((x <<< (4:Nat)) &&& BitVec.ofNat 64 960) ^^^ BitVec.ofNat 64 64 =
    (((x >>> (2:Nat)) &&& BitVec.ofNat 64 15) ^^^ BitVec.ofNat 64 1) <<< (6 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem sbits3 (x : Word) : ((x <<< (4:Nat)) &&& BitVec.ofNat 64 896) ^^^ BitVec.ofNat 64 128 =
    (((x >>> (3:Nat)) &&& BitVec.ofNat 64 7) ^^^ BitVec.ofNat 64 1) <<< (7 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem sbits4 (x : Word) : ((x <<< (4:Nat)) &&& BitVec.ofNat 64 768) ^^^ BitVec.ofNat 64 256 =
    (((x >>> (4:Nat)) &&& BitVec.ofNat 64 3) ^^^ BitVec.ofNat 64 1) <<< (8 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp
theorem sbits5 (x : Word) : ((x <<< (4:Nat)) &&& BitVec.ofNat 64 512) ^^^ BitVec.ofNat 64 512 =
    (((x >>> (5:Nat)) &&& BitVec.ofNat 64 1) ^^^ BitVec.ofNat 64 1) <<< (9 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases j <;> simp

/-- What a subtree start does: only `x1` and `x10` change, and `x10` is the start. -/
structure StartCode (code : List Instr) (h : BitVec 6) (m : Nat) : Prop where
  ok : ∀ s, linearOK s code
  stable : ∀ s, Stable s (seq s code)
  mem : ∀ s, (seq s code).mem = s.mem
  x15 : ∀ s, (seq s code).getReg .x15 = s.getReg .x15
  x22 : ∀ s, (seq s code).getReg .x22 = s.getReg .x22
  x23 : ∀ s, (seq s code).getReg .x23 = s.getReg .x23
  x24 : ∀ s, (seq s code).getReg .x24 = s.getReg .x24
  src : ∀ s, (seq s code).getReg .x10 = s.getReg .x26 +
    ((((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1) <<< (h.toNat+4))

theorem startH_code {mm c : Nat} {h : BitVec 6} {m : Nat} (hm : mm < 2048) (hc : c < 2048) (hm' : m < 2048)
    (bits : ∀ x : Word, ((x <<< (4:Nat)) &&& BitVec.ofNat 64 mm) ^^^ BitVec.ofNat 64 c =
      (((x >>> h.toNat) &&& BitVec.ofNat 64 m) ^^^ BitVec.ofNat 64 1) <<< (h.toNat+4)) :
    StartCode (startH mm c) h m := by
  refine ⟨fun s => ?_,fun s => ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun s => ?_⟩
  · simp only [startH,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  · change s.getReg .x26 + (((s.getReg .x19 <<< (4:Nat)) &&& signExtend12 (BitVec.ofNat 12 mm)) ^^^
      signExtend12 (BitVec.ofNat 12 c)) = _
    rw [se mm hm,se c hc,se m hm',show signExtend12 1 = BitVec.ofNat 64 1 from rfl,bits]

theorem start2 : StartCode (startH 960 64) 2 15 := startH_code (by decide) (by decide) (by decide) sbits2
theorem start3 : StartCode (startH 896 128) 3 7 := startH_code (by decide) (by decide) (by decide) sbits3
theorem start4 : StartCode (startH 768 256) 4 3 := startH_code (by decide) (by decide) (by decide) sbits4
theorem start5 : StartCode (startH 512 512) 5 1 := startH_code (by decide) (by decide) (by decide) sbits5
end bits

theorem StartCode.value {code : List Instr} {h : BitVec 6} {m x : Nat} (sc : StartCode code h m)
    (s : MachineState) (base : s.getReg .x26 = bv x) :
    (seq s code).getReg .x10 = bv (x + 2^(h.toNat+4) *
      ((((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1).toNat)) := by
  rw [sc.src s,base]
  apply BitVec.eq_of_toNat_eq
  simp only [bv,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mul_comm,Nat.add_mod_mod,Nat.mod_add_mod]

/-- The level-one base with a source pointer. -/
def Src (w : Nat) (s : MachineState) : Prop :=
  Ready 2048 w s ∧ ∃ x, s.getReg .x10 = bv x ∧ x%8=0 ∧ x ≤ 8192

theorem startP {code : List Instr} {h : BitVec 6} {m p w L : Nat} (sc : StartCode code h m)
    (ln : code.length = L) (pr : price code = L) (cov : covers p code = true)
    (lo : 2 ≤ h.toNat) (hi : h.toNat ≤ 5) (hm : m+1 = 2^(6-h.toNat)) :
    Piece (Ready 2048 w) (Src w) p (p+L) 0 L 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have run := straight pc cov (sc.ok s)
  rw [pr] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  rw [ln] at pt
  have st := sc.stable s
  let z := ((s.getReg .x19 >>> h.toNat) &&& signExtend12 (BitVec.ofNat 12 m)) ^^^ signExtend12 1
  have p6 : 2^(6-h.toNat) ≤ 16 := by
    calc 2^(6-h.toNat) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 16 := by norm_num
  have bound : z.toNat < 2^(6-h.toNat) := by
    unfold z;rw [BitVec.toNat_xor,BitVec.toNat_and,smallOff (by omega),bv,BitVec.toNat_ofNat,two_pow_64]
    exact Nat.xor_lt_two_pow (Nat.and_le_right.trans_lt (by omega)) (by
      rw [show (signExtend12 1).toNat = 1 from rfl]
      calc 1 < 2^1 := by decide
        _ ≤ 2^(6-h.toNat) := Nat.pow_le_pow_right (by decide) (by omega))
  have top : 2^(h.toNat+4) * 2^(6-h.toNat) = 1024 := by
    rw [← Nat.pow_add,show h.toNat+4+(6-h.toNat) = 10 by omega]
  have al : 2^(h.toNat+4) % 8 = 0 := by
    rw [show h.toNat+4 = 3+(h.toNat+1) by omega,Nat.pow_add]; exact Nat.mul_mod_right _ _
  have mono := Nat.mul_le_mul_left (2^(h.toNat+4)) (show z.toNat+1 ≤ 2^(6-h.toNat) by omega)
  refine ⟨pt,⟨g.saved st.save (st.x12.trans g.dst),2048 + 2^(h.toNat+4) * z.toNat,sc.value s g.base,
    by rw [Nat.add_mod,Nat.mul_mod,al];simp,by rw [Nat.mul_add] at mono;omega⟩,st.rest,?_⟩
  exact ⟨(sc.x15 s).trans cur.fast,(sc.x22 s).trans cur.slow,(sc.x23 s).trans cur.used⟩

theorem levelP {p n w : Nat} (block : covers p (rowsU 64 1 n) = true)
    (wa : w%8=0) (lim : w+32*(n+1) ≤ 8192) :
    Piece (Src w) (Ready 2048 (w+32*(n+1))) p (p+4*n+3) 0 (11*n+10) (n+1) := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  obtain ⟨r,x,hx,xa,xb⟩ := g
  have built := rebuildU (by decide) (by decide) (by decide) n block pc cur
    (row_any x w r.tag hx r.bytes r.dst r.kind) xa wa (by omega) lim
  rw [show (10+1)*n+(9+1) = 11*n+10 by ring,show p+(3+1)*n+(2+1) = p+4*n+3 by ring] at built
  apply built.imp
  rintro t ⟨pt,st,dst,ct,-,-⟩
  exact ⟨pt,r.saved st dst,st.rest,ct⟩

theorem contP {p w k c : Nat} (cov : covers p (contJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k))
    (le : k ≤ w) (ka : k%8=0) (wa : w%8=0) (lim : w ≤ 8192) :
    Piece (Ready 2048 w) (Src w) p (p+1) 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have ok : linearOK s (contJ c) := by
    simp only [contJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have run := straight pc cov ok
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (contJ c)) := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have v : (seq s (contJ c)).getReg .x10 = bv (w-k) := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [g.dst,hc,show w = (w-k)+k by omega,back_off _ _ (by omega),Nat.add_sub_cancel]
  exact ⟨pt,⟨g.saved st.save (st.x12.trans g.dst),w-k,v,by omega,by omega⟩,st.rest,
    cur.fast,cur.slow,cur.used⟩

theorem setS {s : MachineState} {p w k c : Nat} (pc : At p s) (cov : covers p (setJ c) = true)
    (hc : signExtend12 (BitVec.ofNat 12 c) = BitVec.ofNat 64 (2^64-k))
    (le : k ≤ w) (ka : k%8=0) (wa : w%8=0) (lim : w ≤ 8192) (dst : s.getReg .x12 = bv w) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ v.getReg .x2 = s.getReg .x2 ∧
      v.getReg .x15 = s.getReg .x15 ∧ v.getReg .x22 = s.getReg .x22 ∧
      v.getReg .x23 = s.getReg .x23 ∧ v.getReg .x27 = bv (w-k) ∧ Readable (w-k)) := by
  have ok : linearOK s (setJ c) := by
    simp only [setJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  have v : (seq s (setJ c)).getReg .x27 = bv (w-k) := by
    change s.getReg .x12 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [dst,hc,show w = (w-k)+k by omega,back_off _ _ (by omega),Nat.add_sub_cancel]
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,v,
    by omega,by omega⟩

end C19B.Op
