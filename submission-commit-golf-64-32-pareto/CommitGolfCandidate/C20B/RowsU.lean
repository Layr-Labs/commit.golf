import CommitGolfCandidate.C20B.Stage
import CommitGolfCandidate.C19B.OpenFirst

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-! Exact values for the unrolled rebuild rows (`C19B.Op.rowsU`) under one fixed oracle,
and a pass-through stage for the jumps into and out of the unrolled blocks. -/

theorem row_stepU (o : Oracle) (td : TD) {s : MachineState} {p d e x y c a b u j : Nat}
    (he : e ≤ 1) (hd : d < 2048) (cov : covers p (rowU d e) = true) (pc : At p s)
    (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : e = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1)) :
    FixedCut o s (3+e) (10+e) 1 (fun v => At (p+(3+e)) v ∧ Save s v ∧ Row (x+d) (y+32) c v ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = nodes (sparse td) o.compression j ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,tick⟩ := trim_of_covers he rest
  rw [show 3+e=1+e+2 by omega,show 10+e=8+e+2 by omega]
  refine (rebuild_cut o td pc call cut row xa ya xb yb lo hi trimmed left right).bind
    (m := 2) (d := 2) (r := 0) ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  have r := row.move g
  have ok : linearOK t (incU d) := by
    simp only [incU,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : t.getReg .x10 + signExtend12 (BitVec.ofNat 12 d) = bv (x+d) := by
    rw [r.source,smallOff hd]; exact BitVec.ofNat_add_ofNat _ _
  have sy : t.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [r.dst]; exact BitVec.ofNat_add_ofNat y 32
  apply (fixedStraight pt tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+e+(incU d).length = p+(1+e+2) := by
    simp only [incU,List.length_cons,List.length_nil]; omega
  rw [e2] at pv
  have mm : (seq t (incU d)).mem = t.mem := rfl
  have stay : Away t (seq t (incU d)) y 0 := fun z _ => congrFun mm z
  exact ⟨pv,g.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨r.tag,sx,r.bytes,sy,r.kind,r.count⟩,⟨(g.cursor cur).fast,(g.cursor cur).slow,(g.cursor cur).used⟩,
    (show (seq t (incU d)).getReg .x24 = s.getReg .x24 from rg .x24),
    fun z hz => (congrFun mm z).trans (fr z hz),
    (stay.digest ya (by omega) (Or.inr (by omega))).trans val,
    (show (seq t (incU d)).getReg .x27 = s.getReg .x27 from rg .x27)⟩

theorem row_lastU (o : Oracle) (td : TD) {s : MachineState} {p e x y c a b u j : Nat}
    (he : e ≤ 1) (cov : covers p (lastU e) = true) (pc : At p s)
    (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : e = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1)) :
    FixedCut o s (2+e) (9+e) 1 (fun v => At (p+(2+e)) v ∧ Save s v ∧
      v.getReg .x12 = bv (y+32) ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = nodes (sparse td) o.compression j ∧
      v.getReg .x10 = bv x ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,tick⟩ := trim_of_covers he rest
  rw [show 2+e=1+e+1 by omega,show 9+e=8+e+1 by omega]
  refine (rebuild_cut o td pc call cut row xa ya xb yb lo hi trimmed left right).bind
    (m := 1) (d := 1) (r := 0) ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  have r := row.move g
  have ok : linearOK t [.ADDI .x12 .x12 32] := by
    simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sy : t.getReg .x12 + signExtend12 32 = bv (y+32) := by
    rw [r.dst]; exact BitVec.ofNat_add_ofNat y 32
  apply (fixedStraight pt tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+e+[Instr.ADDI .x12 .x12 32].length = p+(1+e+1) := by simp; omega
  rw [e2] at pv
  have mm : (seq t [.ADDI .x12 .x12 32]).mem = t.mem := rfl
  have stay : Away t (seq t [.ADDI .x12 .x12 32]) y 0 := fun z _ => congrFun mm z
  exact ⟨pv,g.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    sy,⟨(g.cursor cur).fast,(g.cursor cur).slow,(g.cursor cur).used⟩,
    (show (seq t [.ADDI .x12 .x12 32]).getReg .x24 = s.getReg .x24 from rg .x24),
    fun z hz => (congrFun mm z).trans (fr z hz),
    (stay.digest ya (by omega) (Or.inr (by omega))).trans val,
    (show (seq t [.ADDI .x12 .x12 32]).getReg .x10 = bv x from r.source),
    (show (seq t [.ADDI .x12 .x12 32]).getReg .x27 = s.getReg .x27 from rg .x27)⟩

/-- Exact value refinement for an unrolled block of `n+1` rows. -/
theorem rebuild_rowsU (o : Oracle) (td : TD) {p d e a b u c : Nat}
    (he : e ≤ 1) (hd : d < 2048) (good : d%8=0) (lod : 64 ≤ d)
    (n : Nat) {x y j : Nat} {s : MachineState} (cov : covers p (rowsU d e n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s)
    (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y d j (n+1) e) :
    FixedCut o s ((3+e)*n+(2+e)) ((10+e)*n+(9+e)) (n+1) (fun v =>
      At (p+(3+e)*n+(2+e)) v ∧ Save s v ∧ v.getReg .x12 = bv (y+32*(n+1)) ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧
      HeapRow td o v y j (n+1) ∧ v.getReg .x10 = bv (x+d*n) ∧ v.getReg .x27 = s.getReg .x27) := by
  induction n generalizing s x y j p with
  | zero =>
    rw [rowsU] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one]
    apply (row_lastU o td (j := j) he cov pc cur row xa ya xb (by omega) lo hi trimmed l r).imp
    rintro v ⟨pv,sv,dv,cv,cc,m,h,xv,kv⟩
    refine ⟨pv,sv,dv,cv,cc,m,?_,xv,kv⟩
    intro i hi
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact h
  | succ n ih =>
    rw [rowsU,covers_append,rowU_len he] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    rw [show (3+e)*(n+1)+(2+e) = (3+e)+((3+e)*n+(2+e)) by ring,
      show (10+e)*(n+1)+(9+e) = (10+e)+((10+e)*n+(9+e)) by ring,
      show n+1+1 = 1+(n+1) by omega]
    have step := row_stepU o td (j := j) he hd cov.1 pc cur row xa ya xb (by omega) lo hi trimmed l r
    refine step.bind (r := n+1) (m := (3+e)*n+(2+e)) (d := (10+e)*n+(9+e)) ?_
    rintro v ⟨pv,sv,rv,cv,cc,m,h,kv⟩
    apply (ih cov.2 pv cv rv (by omega) (by omega) (ins.tail m)).imp
    rintro t ⟨pt,st,dt,ct,carry,keep,out,xt,kt⟩
    refine ⟨by rw [show p+(3+e)*(n+1)+(2+e) = p+(3+e)+(3+e)*n+(2+e) by ring]; exact pt,
      sv.trans st,?_,ct,carry.trans cc,?_,?_,by rw [xt]; congr 1; ring,kt.trans kv⟩
    · rw [dt]; congr 1; omega
    · rw [show 32*(1+(n+1)) = 32+32*(n+1) by omega]
      exact m.join keep
    · rintro (_|i) hi
      · simp only [Nat.mul_zero,Nat.add_zero]
        exact (keep.digest ya (by omega) (Or.inl le_rfl)).trans h
      · rw [show y+32*(i+1)=y+32+32*i by omega,show j+(i+1)=j+1+i by omega]
        exact out i (by omega)

/-- A jump stage: every predicate that depends only on registers and memory
passes through a `JAL x0`. -/
theorem jump_stage {lag : Nat} (o : Oracle) (td : TD) {P : MachineState → Prop} {p q : Nat} {off : BitVec 21}
    (op : atWord p = some (.JAL .x0 off)) (dest : tgt p (signExtend21 off).toNat = some q)
    (keep : ∀ s : MachineState, P s → P (execInstrBr s (.JAL .x0 off))) :
    Stage lag lag o td P P p q [] := by
  intro s b fs pc pre stored stream room
  apply (fixedOrd (o := o) pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl).reaches.imp
  rintro _ rfl
  rw [List.append_nil]
  have c := stream.cursor
  exact ⟨pc_branch pc _ rfl dest,keep s pre,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩

theorem jal_same (s : MachineState) (off : BitVec 21) :
    SameRegs s (execInstrBr s (.JAL .x0 off)) := ⟨Protect.refl _,fun _ => rfl⟩

theorem row_lastUN (o : Oracle) (td : TD) {s : MachineState} {p e x y c a b u j : Nat}
    (he : e ≤ 1) (cov : covers p (lastUN e) = true) (pc : At p s)
    (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : e = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1)) :
    FixedCut o s (1+e) (8+e) 1 (fun v => At (p+(1+e)) v ∧ Save s v ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = nodes (sparse td) o.compression j ∧
      v.getReg .x10 = bv x ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,rest⟩ := covers_at cov
  obtain ⟨cut,_⟩ := trim_of_covers (l := []) he (by simpa using rest)
  refine (rebuild_cut o td pc call cut row xa ya xb yb lo hi trimmed left right).imp ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  have r := row.move g
  rw [Nat.add_assoc] at pt
  exact ⟨pt,g.stable.save,⟨(g.cursor cur).fast,(g.cursor cur).slow,(g.cursor cur).used⟩,
    rg .x24,fr,val,r.source,rg .x27⟩

theorem rebuild_rowsUN (o : Oracle) (td : TD) {p d e a b u c : Nat}
    (he : e ≤ 1) (hd : d < 2048) (good : d%8=0) (lod : 64 ≤ d)
    (n : Nat) {x y j : Nat} {s : MachineState} (cov : covers p (rowsUN d e n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row x y c s)
    (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y d j (n+1) e) :
    FixedCut o s ((3+e)*n+(1+e)) ((10+e)*n+(8+e)) (n+1) (fun v =>
      At (p+(3+e)*n+(1+e)) v ∧ Save s v ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧
      HeapRow td o v y j (n+1) ∧ v.getReg .x10 = bv (x+d*n) ∧ v.getReg .x27 = s.getReg .x27) := by
  induction n generalizing s x y j p with
  | zero =>
    rw [rowsUN] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one]
    apply (row_lastUN o td (j := j) he cov pc cur row xa ya xb (by omega) lo hi trimmed l r).imp
    rintro v ⟨pv,sv,cv,cc,m,h,xv,kv⟩
    refine ⟨pv,sv,cv,cc,m,?_,xv,kv⟩
    intro i hi
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact h
  | succ n ih =>
    rw [rowsUN,covers_append,rowU_len he] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r
    rw [show (3+e)*(n+1)+(1+e) = (3+e)+((3+e)*n+(1+e)) by ring,
      show (10+e)*(n+1)+(8+e) = (10+e)+((10+e)*n+(8+e)) by ring,
      show n+1+1 = 1+(n+1) by omega]
    have step := row_stepU o td (j := j) he hd cov.1 pc cur row xa ya xb (by omega) lo hi trimmed l r
    refine step.bind (r := n+1) (m := (3+e)*n+(1+e)) (d := (10+e)*n+(8+e)) ?_
    rintro v ⟨pv,sv,rv,cv,cc,m,h,kv⟩
    apply (ih cov.2 pv cv rv (by omega) (by omega) (ins.tail m)).imp
    rintro t ⟨pt,st,ct,carry,keep,out,xt,kt⟩
    refine ⟨by rw [show p+(3+e)*(n+1)+(1+e) = p+(3+e)+(3+e)*n+(1+e) by ring]; exact pt,
      sv.trans st,ct,carry.trans cc,?_,?_,by rw [xt]; congr 1; ring,kt.trans kv⟩
    · rw [show 32*(1+(n+1)) = 32+32*(n+1) by omega]
      exact m.join keep
    · rintro (_|i) hi
      · simp only [Nat.mul_zero,Nat.add_zero]
        exact (keep.digest ya (by omega) (Or.inl le_rfl)).trans h
      · rw [show y+32*(i+1)=y+32+32*i by omega,show j+(i+1)=j+1+i by omega]
        exact out i (by omega)

theorem row_stepDown (o : Oracle) (td : TD) {s : MachineState} {p x y c a b u j : Nat}
    (cov : covers p rowDown = true) (pc : At p s)
    (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) (hx : 416 ≤ x) (hy : 32 ≤ y)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : 0 = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1)) :
    FixedCut o s 3 10 1 (fun v => At (p+3) v ∧ Save s v ∧ Row (x-416) (y-32) c v ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = nodes (sparse td) o.compression j ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,tick⟩ := covers_at cov
  rw [show (3:Nat) = (1+0)+2 by rfl, show (10:Nat) = (8+0)+2 by rfl]
  refine (rebuild_cut o td (e := 0) pc call (Or.inl rfl) row xa ya xb yb lo hi trimmed left right).bind
    (m := 2) (d := 2) (r := 0) ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  have r := row.move g
  have ok : linearOK t decU := by
    simp only [decU,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sx : t.getReg .x10 + signExtend12 3680 = bv (x-416) := by
    rw [r.source,show signExtend12 3680 = BitVec.ofNat 64 (2^64-416) by decide]
    exact sub_bv x 416 hx (by decide)
  have sy : t.getReg .x12 + signExtend12 4064 = bv (y-32) := by
    rw [r.dst,show signExtend12 4064 = BitVec.ofNat 64 (2^64-32) by decide]
    exact sub_bv y 32 hy (by decide)
  apply (fixedStraight pt tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+0+decU.length = p+3 := rfl
  rw [e2] at pv
  have mm : (seq t decU).mem = t.mem := rfl
  have stay : Away t (seq t decU) y 0 := fun z _ => congrFun mm z
  exact ⟨pv,g.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    ⟨r.tag,sx,r.bytes,sy,r.kind,r.count⟩,⟨(g.cursor cur).fast,(g.cursor cur).slow,(g.cursor cur).used⟩,
    (show (seq t decU).getReg .x24 = s.getReg .x24 from rg .x24),
    fun z hz => (congrFun mm z).trans (fr z hz),
    (stay.digest ya (by omega) (Or.inr (by omega))).trans val,
    (show (seq t decU).getReg .x27 = s.getReg .x27 from rg .x27)⟩

theorem row_lastDown (o : Oracle) (td : TD) {s : MachineState} {p x y c a b u j : Nat}
    (cov : covers p lastDown = true) (pc : At p s)
    (cur : Cursor a b u s) (row : Row x y c s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ j) (hi : j < LENGTH) (trimmed : 0 = if j < LENGTH/2 then 1 else 0)
    (left : readBuffer s x 32 = nodes (sparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = nodes (sparse td) o.compression (2*j+1)) :
    FixedCut o s 2 9 1 (fun v => At (p+2) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y 32 ∧
      readBuffer v y 32 = nodes (sparse td) o.compression j ∧ v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨call,tick⟩ := covers_at cov
  rw [show (2:Nat) = (1+0)+1 by rfl, show (9:Nat) = (8+0)+1 by rfl]
  refine (rebuild_cut o td (e := 0) pc call (Or.inl rfl) row xa ya xb yb lo hi trimmed left right).bind
    (m := 1) (d := 1) (r := 0) ?_
  rintro t ⟨pt,val,rg,fr⟩
  have mem : Away s t y 32 := fr
  have g : SameRegs s t := ⟨mem.protect (by omega),rg⟩
  have ok : linearOK t [.ADDI .x12 .x0 1536] := by
    simp only [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have sy : t.getReg .x0 + signExtend12 1536 = bv 1536 := by
    rw [show t.getReg .x0 = 0#64 from rfl]; decide
  apply (fixedStraight pt tick ok).imp
  rintro _ ⟨pv,rfl⟩
  have e2 : p+1+0+[Instr.ADDI .x12 .x0 1536].length = p+2 := rfl
  rw [e2] at pv
  have mm : (seq t [.ADDI .x12 .x0 1536]).mem = t.mem := rfl
  have stay : Away t (seq t [.ADDI .x12 .x0 1536]) y 0 := fun z _ => congrFun mm z
  exact ⟨pv,g.stable.save.trans ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,
    sy,⟨(g.cursor cur).fast,(g.cursor cur).slow,(g.cursor cur).used⟩,
    (show (seq t [.ADDI .x12 .x0 1536]).getReg .x24 = s.getReg .x24 from rg .x24),
    fun z hz => (congrFun mm z).trans (fr z hz),
    (stay.digest ya (by omega) (Or.inr (by omega))).trans val,
    (show (seq t [.ADDI .x12 .x0 1536]).getReg .x27 = s.getReg .x27 from rg .x27)⟩

theorem Inputs.init {td : TD} {o : Oracle} {s v : MachineState} {x y d j n e : Nat}
    (h : Inputs td o s x y d j (n+1) e) (keep : Away s v (y+32*n) 32) :
    Inputs td o v x y d j n e := by
  intro i hi
  obtain ⟨al,lim,sep,lo,lt,cut,left,right⟩ := h i (by omega)
  refine ⟨al,lim,by omega,lo,lt,cut,?_,?_⟩
  · exact (keep.digest al (by omega) (by omega)).trans left
  · exact (keep.digest (x := x+d*i+32) (by omega) (by omega) (by omega)).trans right

/-- Exact value refinement for a downward unrolled block of `n+1` rows (`n` down to `0`). -/
theorem rebuild_rowsDown (o : Oracle) (td : TD) {p a b u c : Nat}
    (n : Nat) {x y j : Nat} {s : MachineState} (cov : covers p (rowsDown n) = true)
    (pc : At p s) (cur : Cursor a b u s) (row : Row (x+416*n) (y+32*n) c s)
    (ya : y%8=0) (yb : y+32*(n+1) ≤ 8192)
    (ins : Inputs td o s x y 416 j (n+1) 0) :
    FixedCut o s (3*n+2) (10*n+9) (n+1) (fun v =>
      At (p+3*n+2) v ∧ Save s v ∧ v.getReg .x12 = bv 1536 ∧
      Cursor a b u v ∧ v.getReg .x24 = s.getReg .x24 ∧ Away s v y (32*(n+1)) ∧
      HeapRow td o v y j (n+1)) := by
  induction n generalizing s p with
  | zero =>
    rw [rowsDown] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at xa xb l r row
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one]
    apply (row_lastDown o td (j := j) cov pc cur row xa ya xb (by omega) lo hi trimmed l r).imp
    rintro v ⟨pv,sv,dv,cv,cc,m,h,-⟩
    refine ⟨pv,sv,dv,cv,cc,m,?_⟩
    intro i hi
    rw [show i=0 by omega,Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact h
  | succ n ih =>
    rw [rowsDown,covers_append,rowDown_len] at cov
    obtain ⟨xa,xb,_,lo,hi,trimmed,l,r⟩ := ins (n+1) (by omega)
    rw [show 3*(n+1)+2 = 3+(3*n+2) by ring,
      show 10*(n+1)+9 = 10+(10*n+9) by ring,
      show n+1+1 = 1+(n+1) by omega]
    have step := row_stepDown o td (j := j+(n+1)) cov.1 pc cur row xa (by omega) xb (by omega)
      (by omega) (by omega) lo hi trimmed l r
    refine step.bind (r := n+1) (m := 3*n+2) (d := 10*n+9) ?_
    rintro v ⟨pv,sv,rv,cv,cc,m,h,-⟩
    have rv' : Row (x+416*n) (y+32*n) c v := by
      rwa [show x+416*(n+1)-416 = x+416*n by omega, show y+32*(n+1)-32 = y+32*n by omega] at rv
    apply (ih cov.2 pv cv rv' (by omega) (ins.init m)).imp
    rintro t ⟨pt,st,dt,ct,carry,keep,out⟩
    refine ⟨by rw [show p+3*(n+1)+2 = p+3+3*n+2 by ring]; exact pt,
      sv.trans st,dt,ct,carry.trans cc,?_,?_⟩
    · intro z hz
      exact (keep z (by omega)).trans (m z (by omega))
    · intro i hi
      by_cases eq : i = n+1
      · subst eq
        exact (keep.digest (x := y+32*(n+1)) (by omega) (by omega) (Or.inr le_rfl)).trans h
      · exact out i (by omega)

end C20B
