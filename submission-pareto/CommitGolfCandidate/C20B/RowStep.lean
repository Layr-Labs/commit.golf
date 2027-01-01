import CommitGolfCandidate.C20B.Compression

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def Away (s t : MachineState) (y size : Nat) : Prop :=
  ∀ z : Word, z.toNat < y ∨ y+size ≤ z.toNat → t.mem z = s.mem z

theorem Away.digest {s t : MachineState} {y size x : Nat} (h : Away s t y size)
    (al : x%8=0) (lim : x+32 ≤ 68719476736)
    (far : x+32 ≤ y ∨ y+size ≤ x) :
    readBuffer t x 32 = readBuffer s x 32 := by
  apply read_buffer_of_words t x 32 al
  intro i hi
  rw [read_buffer_word s _ _ _ al (by omega)]
  apply h (bv (x+8*i))
  rw [bv,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x+8*i < 2^64)]
  omega

theorem Away.join {s t v : MachineState} {y n k : Nat}
    (a : Away s t y n) (b : Away t v (y+n) k) : Away s v y (n+k) := by
  intro z hz
  exact (b z (by omega)).trans (a z (by omega))

theorem Away.protect {s t : MachineState} {y n : Nat} (a : Away s t y n)
    (lo : y+n ≤ 17179869184) : Protect s t := fun z hz _ => a z (Or.inr (by omega))

theorem latch (o : Oracle) {m : MachineState} {p d e x y n a b u : Nat} {off : BitVec 13}
    (code : LoopCode p d e off) (pm : At (p+1+e+3) m) (rm : Row x y n m)
    (cm : Cursor a b u m) (nb : n < 32) :
    FixedCut o m 1 1 0 (fun t => At (if n=0 then p+1+e+3+1 else p) t ∧
      SameRegs m t ∧ Row x y n t ∧ Cursor a b u t ∧ t.mem = m.mem) := by
  have op := code.latch
  have bound : p+1+e+3 < 10819 := by by_contra h';simp [atWord,h'] at op
  apply (fixedOrd pm op (by simp) (t := execInstrBr m (.BNE .x6 .x0 off)) rfl).imp
  rintro _ rfl
  have eq : m.getReg .x6 = m.getReg .x0 ↔ n=0 := by
    rw [rm.count]
    change bv n = 0#64 ↔ _
    constructor
    · intro en;have hc := congrArg BitVec.toNat en
      change n%18446744073709551616=0 at hc;omega
    · intro en;rw [en]
  have stay (v : Word) : SameRegs m (m.setPC v) := ⟨Protect.refl _,fun _ => rfl⟩
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases z0 : n=0
  · rw [ite_eq_right (not_not.mpr z0),ite_eq_left z0]
    exact ⟨pc_next pm (by omega),stay _,rm.move (stay _),(stay _).cursor cm,rfl⟩
  · rw [ite_eq_left z0,ite_eq_right z0]
    exact ⟨pc_branch pm _ rfl code.dest,stay _,rm.move (stay _),(stay _).cursor cm,rfl⟩

theorem tick (o : Oracle) {s : MachineState} {p d x y n a b u : Nat}
    (pc : At p s) (cov : covers p (incRow d) = true) (hd : d < 2048)
    (h : Row x y (n+1) s) (cur : Cursor a b u s) :
    FixedCut o s 3 3 0 (fun v => At (p+3) v ∧ Save s v ∧ Row (x+d) (y+32) n v ∧
      Cursor a b u v ∧ v.mem = s.mem ∧ v.getReg .x24 = s.getReg .x24) := by
  have ok : linearOK s (incRow d) := by
    simp only [incRow,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have e : s.getReg .x6 + signExtend12 4095 = bv n := by
    rw [h.count,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 by rfl,BitVec.add_zero]
  have sx : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [h.source,smallOff hd];exact BitVec.ofNat_add_ofNat _ _
  have sy : s.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [h.dst];exact BitVec.ofNat_add_ofNat y 32
  apply (fixedStraight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨h.tag,sx,h.bytes,sy,h.kind,e⟩,⟨cur.fast,cur.slow,cur.used⟩,rfl,rfl⟩

theorem row_step (o : Oracle) (td : TD) {s : MachineState} {p d e x y n a b u j : Nat}
    {off : BitVec 13} (code : LoopCode p d e off) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y (n+1) s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) (nb : n < 32)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : e = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = gnodes (gsparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = gnodes (gsparse td) o.compression (2*j+1)) :
    FixedCut o s (5+e) (12+e) 1 (fun v => At (if n=0 then p+1+e+3+1 else p) v ∧
      Save s v ∧ Row (x+d) (y+32) n v ∧ Cursor a b u v ∧
      v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = gnodes (gsparse td) o.compression j) := by
  rw [show 5+e=1+e+4 by omega,show 12+e=8+e+4 by omega]
  refine (rebuild_cut o td pc code.call code.cut row xa ya xb yb lo hi trimmed left right).bind
    (m := 4) (d := 4) (r := 0) ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  refine (tick o pt code.tick code.hi (row.move g) (g.cursor cur)).bind
    (m := 1) (d := 1) (r := 0) ?_
  rintro m ⟨pm,sm,rm,cm,mm,carry⟩
  apply (latch o code pm rm cm nb).imp
  rintro v ⟨pv,sv,rv,cv,mv⟩
  have eq := mv.trans mm
  have stay : Away t v y 0 := fun z _ => congrFun eq z
  exact ⟨pv, (g.stable.save.trans sm).trans sv.stable.save,rv,cv,
    (sv.reg _).trans (carry.trans (rg _)),fun z hz => (congrFun eq z).trans (fr z hz),
    (stay.digest ya (by omega) (Or.inr (by omega))).trans val⟩
end C20B
