import CommitGolfCandidate.C19B.OpenRow

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One induction handles the five concrete compression loops, with their
different increments, optional truncation and exact call prices. -/

structure LoopCode (p d e : Nat) (off : BitVec 13) : Prop where
  call : atWord p = some .ECALL
  cut : trimOp (p+1) e
  tick : covers (p+1+e) (incRow d) = true
  latch : atWord (p+1+e+3) = some (.BNE .x6 .x0 off)
  dest : tgt (p+1+e+3) (signExtend13 off).toNat = some p
  good : d%8=0
  lo : 64 ≤ d
  hi : d < 2048

theorem cycle_row {p d e x y n a b u : Nat} {off : BitVec 13} {s : MachineState}
    (code : LoopCode p d e off) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y (n+1) s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) (nb : n < 32) :
    Seg s (12+e) 1 (fun v => At (if n=0 then p+1+e+3+1 else p) v ∧
      Save s v ∧ Row (x+d) (y+32) n v ∧ Cursor a b u v) := by
  rw [show 12+e=8+(e+(3+1)) by omega]
  refine (compress pc code.call row xa ya xb yb).bind (a := e+(3+1)) (b := 0) ?_
  rintro t ⟨pt,g⟩
  refine (trim pt code.cut (row.move g).dst ya yb (row.move g).tag).bind (a := 3+1) (b := 0) ?_
  rintro z ⟨pz,j⟩
  have h := g.trans j
  refine (inc pz code.tick code.hi (row.move h) (h.cursor cur)).bind (a := 1) (b := 0) ?_
  rintro m ⟨pm,sm,rm,cm⟩
  have op := code.latch
  have bound : p+1+e+3 < 10819 := by by_contra h';simp [atWord,h'] at op
  apply ord pm op (by simp) (t := execInstrBr m (.BNE .x6 .x0 off)) rfl rfl (by exact Nat.le_refl 1)
  have eq : m.getReg .x6 = m.getReg .x0 ↔ n=0 := by
    rw [rm.count]
    change bv n = 0#64 ↔ _
    constructor
    · intro en;have hc := congrArg BitVec.toNat en
      change n%18446744073709551616=0 at hc;omega
    · intro en;rw [en]
  have stay (v : Word) : SameRegs m (m.setPC v) := ⟨Protect.refl _,fun _ => rfl⟩
  have keep (v : Word) := (h.stable.save.trans sm).trans (stay v).stable.save
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases z0 : n=0
  · rw [ite_eq_right (not_not.mpr z0),ite_eq_left z0]
    exact ⟨pc_next pm (by omega),keep _,rm.move (stay _),(stay _).cursor cm⟩
  · rw [ite_eq_left z0,ite_eq_right z0]
    exact ⟨pc_branch pm _ rfl code.dest,keep _,rm.move (stay _),(stay _).cursor cm⟩

theorem rebuild {p d e a b u : Nat} {off : BitVec 13} (code : LoopCode p d e off)
    (n : Nat) {x y : Nat} {s : MachineState} (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y (n+1) s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+d*(n+1) ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) (nb : n < 32) :
    Seg s ((12+e)*(n+1)) (n+1) (fun v => At (p+1+e+3+1) v ∧ Save s v ∧
      v.getReg .x12 = bv (y+32*(n+1)) ∧ Cursor a b u v) := by
  induction n generalizing s x y with
  | zero =>
    rw [Nat.mul_one] at xb ⊢
    apply (cycle_row code pc cur row xa ya (by have := code.lo;omega) (by omega) nb).imp
    rintro v ⟨pv,sv,rv,cv⟩
    exact ⟨pv,sv,rv.dst,cv⟩
  | succ n ih =>
    have lhs : x+d+d*(n+1) ≤ 68719476736 := by rw [Nat.mul_succ d (n+1)] at xb;omega
    rw [Nat.mul_succ (12+e) (n+1),Nat.add_comm _ (12+e),show n+1+1=1+(n+1) by omega]
    refine (cycle_row code pc cur row xa ya (by have := code.lo;omega) (by omega) nb).bind ?_
    rintro v ⟨pv,sv,rv,cv⟩
    rw [ite_eq_right (by omega : n+1≠0)] at pv
    apply (ih pv cv rv (by have := code.good;omega) (by omega) lhs (by omega) (by omega)).imp
    rintro t ⟨pt,st,dt,ct⟩
    refine ⟨pt,sv.trans st,?_,ct⟩
    rw [dt]; congr 1;omega

end C19B.Op
