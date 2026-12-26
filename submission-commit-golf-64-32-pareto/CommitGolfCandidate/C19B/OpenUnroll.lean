import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Unrolled rebuild rows. The five per-record compression loops now run as
straight-line blocks in otherwise unused opening words: each row is the call, the
optional scratch trim and the two pointer bumps, and the final row omits the dead
source bump. The loop counter `x6` is never written, so the row record keeps
whatever value it holds. -/

def incU (d : Nat) : List Instr := [.ADDI .x10 .x10 (BitVec.ofNat 12 d), .ADDI .x12 .x12 32]
def trimL (e : Nat) : List Instr := if e = 5 then mask5 46 else if e = 1 then [.SH .x12 .x0 22] else []
def rowU (d e : Nat) : List Instr := .ECALL :: (trimL e ++ incU d)
def lastU (e : Nat) : List Instr := .ECALL :: (trimL e ++ [.ADDI .x12 .x12 32])
def rowsU (d e : Nat) : Nat → List Instr
  | 0 => lastU e
  | n+1 => rowU d e ++ rowsU d e n

theorem trimL_len {e : Nat} (he : e ≤ 1 ∨ e = 5) : (trimL e).length = e := by
  unfold trimL; split_ifs <;> simp [mask5] <;> omega

theorem rowU_len {d e : Nat} (he : e ≤ 1 ∨ e = 5) : (rowU d e).length = 3+e := by
  simp only [rowU,List.length_cons,List.length_append,trimL_len he,incU,List.length_nil]; omega

theorem trim_of_covers {p e : Nat} {l : List Instr} (he : e ≤ 1 ∨ e = 5)
    (h : covers p (trimL e ++ l) = true) : trimOp p e ∧ covers (p+e) l = true := by
  obtain ⟨cov,rest⟩ := (covers_append _ _ _).mp h
  rw [trimL_len he] at rest
  refine ⟨?_,rest⟩
  rcases (show e = 0 ∨ e = 1 ∨ e = 5 by omega) with rfl|rfl|rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨rfl,(covers_at (l := []) (i := .SH .x12 .x0 22) cov).1⟩)
  · exact Or.inl ⟨rfl,cov⟩

theorem row_any (x y : Nat) {s : MachineState} (tag : s.getReg .x5 = 0) (src : s.getReg .x10 = bv x)
    (bytes : s.getReg .x11 = 64) (dst : s.getReg .x12 = bv y) (kind : s.getReg .x13 = 0) :
    Row x y (s.getReg .x6).toNat s :=
  ⟨tag,src,bytes,dst,kind,by simp [bv]⟩

theorem jumpR {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q) :
    Seg s 1 0 (fun v => At q v ∧ SameRegs s v) := by
  apply ord pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl rfl (by exact Nat.le_refl 1)
  exact ⟨pc_branch pc (signExtend21 off) rfl dest,Protect.refl _,fun _ => rfl⟩

theorem cycleU {p d e x y c a b u : Nat} {s : MachineState} (he : e ≤ 1 ∨ e = 5) (hd : d < 2048)
    (cov : covers p (rowU d e) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    Seg s (10+e) 1 (fun v => At (p+(3+e)) v ∧ Save s v ∧ Row (x+d) (y+32) c v ∧
      Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,tick⟩ := trim_of_covers he rest
  rw [show 10+e = 8+(e+2) by omega]
  refine (compress pc call row xa ya xb yb).bind (a := e+2) (b := 0) ?_
  rintro t ⟨pt,g⟩
  refine (trim pt cut (row.move g).dst ya yb (row.move g).tag).bind (a := 2) (b := 0) ?_
  rintro z ⟨pz,j⟩
  have h := g.trans j
  have r := row.move h
  have ok : linearOK z (incU d) := by
    simp only [incU,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : z.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [r.source,smallOff hd]; exact BitVec.ofNat_add_ofNat _ _
  have sy : z.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [r.dst]; exact BitVec.ofNat_add_ofNat y 32
  apply (straight pz tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+e+(incU d).length = p+(3+e) := by simp only [incU,List.length_cons,List.length_nil]; omega
  rw [e2] at pv
  exact ⟨pv,h.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨r.tag,sx,r.bytes,sy,r.kind,r.count⟩,⟨(h.cursor cur).fast,(h.cursor cur).slow,(h.cursor cur).used⟩,
    show (seq z (incU d)).getReg .x27 = s.getReg .x27 from h.reg .x27⟩

theorem lastRowU {p e x y c a b u : Nat} {s : MachineState} (he : e ≤ 1 ∨ e = 5)
    (cov : covers p (lastU e) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    Seg s (9+e) 1 (fun v => At (p+(2+e)) v ∧ Save s v ∧ v.getReg .x12 = bv (y+32) ∧
      Cursor a b u v ∧ v.getReg .x10 = bv x ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,tick⟩ := trim_of_covers he rest
  rw [show 9+e = 8+(e+1) by omega]
  refine (compress pc call row xa ya xb yb).bind (a := e+1) (b := 0) ?_
  rintro t ⟨pt,g⟩
  refine (trim pt cut (row.move g).dst ya yb (row.move g).tag).bind (a := 1) (b := 0) ?_
  rintro z ⟨pz,j⟩
  have h := g.trans j
  have r := row.move h
  have ok : linearOK z [.ADDI .x12 .x12 32] := by
    simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sy : z.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [r.dst]; exact BitVec.ofNat_add_ofNat y 32
  apply (straight pz tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+e+[Instr.ADDI .x12 .x12 32].length = p+(2+e) := by simp; omega
  rw [e2] at pv
  exact ⟨pv,h.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    sy,⟨(h.cursor cur).fast,(h.cursor cur).slow,(h.cursor cur).used⟩,
    show (seq z [Instr.ADDI .x12 .x12 32]).getReg .x10 = bv x from r.source,
    show (seq z [Instr.ADDI .x12 .x12 32]).getReg .x27 = s.getReg .x27 from h.reg .x27⟩

theorem rebuildU {p d e a b u c : Nat} (he : e ≤ 1 ∨ e = 5) (hd : d < 2048) (good : d%8=0)
    (n : Nat) {x y : Nat} {s : MachineState} (cov : covers p (rowsU d e n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+d*n+64 ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) :
    Seg s ((10+e)*n+(9+e)) (n+1) (fun v => At (p+(3+e)*n+(2+e)) v ∧ Save s v ∧
      v.getReg .x12 = bv (y+32*(n+1)) ∧ Cursor a b u v ∧ v.getReg .x10 = bv (x+d*n) ∧
      v.getReg .x27 = s.getReg .x27) := by
  induction n generalizing s x y p with
  | zero =>
    rw [rowsU] at cov
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at xb ⊢
    apply (lastRowU he cov pc cur row xa ya xb (by omega)).imp
    rintro v ⟨pv,sv,dv,cv,xv,kv⟩
    exact ⟨pv,sv,dv,cv,xv,kv⟩
  | succ n ih =>
    rw [rowsU,covers_append,rowU_len he] at cov
    rw [show (10+e)*(n+1)+(9+e) = (10+e)+((10+e)*n+(9+e)) by ring,
      show n+1+1 = 1+(n+1) by omega]
    refine (cycleU he hd cov.1 pc cur row xa ya (by rw [Nat.mul_succ] at xb; omega) (by omega)).bind ?_
    rintro v ⟨pv,sv,rv,cv,kv⟩
    apply (ih cov.2 pv cv rv (by omega) (by omega) (by rw [Nat.mul_succ] at xb; omega)
      (by omega)).imp
    rintro t ⟨pt,st,dt,ct,xt,kt⟩
    refine ⟨by rw [show p+(3+e)*(n+1)+(2+e) = p+(3+e)+(3+e)*n+(2+e) by ring]; exact pt,
      sv.trans st,?_,ct,?_,kt.trans kv⟩
    · rw [dt]; congr 1; omega
    · rw [xt]; congr 1; ring

def lastUN (e : Nat) : List Instr := .ECALL :: trimL e
def rowsUN (d e : Nat) : Nat → List Instr
  | 0 => lastUN e
  | n+1 => rowU d e ++ rowsUN d e n

theorem lastRowUN {p e x y c a b u : Nat} {s : MachineState} (he : e ≤ 1 ∨ e = 5)
    (cov : covers p (lastUN e) = true) (pc : At p s) (cur : Cursor a b u s)
    (row : Row x y c s) (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    Seg s (8+e) 1 (fun v => At (p+(1+e)) v ∧ Save s v ∧
      Cursor a b u v ∧ v.getReg .x10 = bv x ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,_⟩ := trim_of_covers (l := []) he (by simpa using rest)
  refine (compress pc call row xa ya xb yb).bind (a := e) (b := 0) ?_
  rintro t ⟨pt,g⟩
  apply (trim pt cut (row.move g).dst ya yb (row.move g).tag).imp
  rintro z ⟨pz,j⟩
  have h := g.trans j
  have r := row.move h
  rw [show p+1+e = p+(1+e) by omega] at pz
  exact ⟨pz,h.stable.save,⟨(h.cursor cur).fast,(h.cursor cur).slow,(h.cursor cur).used⟩,
    r.source,h.reg .x27⟩

theorem rebuildUN {p d e a b u c : Nat} (he : e ≤ 1 ∨ e = 5) (hd : d < 2048) (good : d%8=0)
    (n : Nat) {x y : Nat} {s : MachineState} (cov : covers p (rowsUN d e n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+d*n+64 ≤ 68719476736) (yb : y+32*(n+1) ≤ 8192) :
    Seg s ((10+e)*n+(8+e)) (n+1) (fun v => At (p+(3+e)*n+(1+e)) v ∧ Save s v ∧
      Cursor a b u v ∧ v.getReg .x10 = bv (x+d*n) ∧ v.getReg .x27 = s.getReg .x27) := by
  induction n generalizing s x y p with
  | zero =>
    rw [rowsUN] at cov
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at xb ⊢
    exact lastRowUN he cov pc cur row xa ya xb (by omega)
  | succ n ih =>
    rw [rowsUN,covers_append,rowU_len he] at cov
    rw [show (10+e)*(n+1)+(8+e) = (10+e)+((10+e)*n+(8+e)) by ring,
      show n+1+1 = 1+(n+1) by omega]
    refine (cycleU he hd cov.1 pc cur row xa ya (by rw [Nat.mul_succ] at xb; omega) (by omega)).bind ?_
    rintro v ⟨pv,sv,rv,cv,kv⟩
    apply (ih cov.2 pv cv rv (by omega) (by omega) (by rw [Nat.mul_succ] at xb; omega)
      (by omega)).imp
    rintro t ⟨pt,st,ct,xt,kt⟩
    refine ⟨by rw [show p+(3+e)*(n+1)+(1+e) = p+(3+e)+(3+e)*n+(1+e) by ring]; exact pt,
      sv.trans st,ct,?_,kt.trans kv⟩
    rw [xt]; congr 1; ring

end C19B.Op
