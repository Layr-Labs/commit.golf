import CommitGolfCandidate.C20B.RowsU

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def groupBase (i : Index) (n : Nat) := (262144+i.val/64)*n

structure Layer (td : TD) (o : Oracle) (i : Index) (x n : Nat) (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready x (x+32*n) s
  row : HeapRow td o s x (groupBase i n) n

theorem Layer.move {td : TD} {o : Oracle} {i : Index} {x n : Nat} {s v : MachineState}
    (h : Layer td o i x n s) (st : Stable s v) (al : x%8=0) (lim : x+32*n ≤ 8192)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : Layer td o i x n v := by
  have m : Away s v proofBase (2^64) := by
    intro z hz
    apply keep z
    have := z.isLt
    omega
  refine ⟨h.pick.stable st,h.ready.saved st.save (st.x12.trans h.ready.dst),?_⟩
  intro k hk
  rw [m.digest (x := x+32*k) (by omega) (by omega) (Or.inl (by unfold proofBase; omega))]
  exact h.row k hk

structure Config (td : TD) (o : Oracle) (i : Index) (y n d e : Nat) (s : MachineState) : Prop where
  pick : Chosen i s
  ready : Ready y y s
  src : ∃ x c, Row x y c s ∧ Inputs td o s x y d (groupBase i n) n e

theorem Config.jump {td : TD} {o : Oracle} {i : Index} {y n d e : Nat} {s : MachineState}
    (h : Config td o i y n d e s) (off : BitVec 21) :
    Config td o i y n d e (execInstrBr s (.JAL .x0 off)) := by
  have g := jal_same s off
  obtain ⟨x,c,row,ins⟩ := h.src
  exact ⟨h.pick.stable g.stable,h.ready.saved g.stable.save ((g.reg _).trans h.ready.dst),
    x,c,row.move g,ins⟩

theorem Layer.jump {td : TD} {o : Oracle} {i : Index} {x n : Nat} {s : MachineState}
    (h : Layer td o i x n s) (al : x%8=0) (lim : x+32*n ≤ 8192) (off : BitVec 21) :
    Layer td o i x n (execInstrBr s (.JAL .x0 off)) :=
  h.move (jal_same s off).stable al lim (fun _ _ => rfl)

theorem build_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p d e n y z : Nat}
    (he : e ≤ 1 ∨ e = 5) (hd : d < 2048) (good : d%8=0) (lod : 64 ≤ d)
    (cov : covers p (rowsU d e n) = true) (hz : p+(3+e)*n+(2+e) = z)
    (al : y%8=0) (lim : y+32*(n+1) ≤ 8192) :
    Stage lag lag o td (Config td o i y (n+1) d e) (Layer td o i y (n+1)) p z [] := by
  intro s b fs pc pre stored stream room
  rw [List.append_nil] at room ⊢
  obtain ⟨x,c,row,ins⟩ := pre.src
  rw [← hz]
  apply (rebuild_rowsU o td he hd good lod n cov pc stream.cursor row al lim ins).reaches.imp
  rintro v ⟨pv,sv,dst,cur,c,keep,out,-,-⟩
  have ch := pre.pick
  refine ⟨pv,⟨⟨ch.env.move sv.rest sv.x19,sv.x19.trans ch.idx⟩,pre.ready.saved sv dst,out⟩,
    ⟨sv.rest,fun z lo _ => keep z (Or.inr (by omega))⟩,?_⟩
  exact stream.move room (fun z lo => keep z (Or.inr (by unfold proofBase at lo;omega))) cur c

theorem fixedJumpB (o : Oracle) {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : (bv (4096 + 4*p) + signExtend21 off).toNat = 4096 + 4*q) :
    FixedCut o s 1 1 0 (fun t => At q t ∧ t = s.setPC (s.pc + signExtend21 off)) := by
  apply (fixedOrd (o := o) pc op (by simp) (t := s.setPC (s.pc + signExtend21 off)) (by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg])).imp
  rintro _ rfl
  refine ⟨?_, rfl⟩
  unfold At at pc ⊢
  have hpc : s.pc = bv (4096 + 4*p) := by
    apply BitVec.eq_of_toNat_eq
    rw [pc, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (s.pc + signExtend21 off).toNat = 4096 + 4*q
  rw [hpc, dest]

theorem configure_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) :
    Stage lag lag o td (fun s => Chosen i s ∧ Consts s) (fun s => Config td o i 2048 32 416 1 s ∧ Consts s)
      2827 2834 [] := by
  intro s b fs pc ⟨pre,k⟩ stored stream room
  have ok : linearOK (s.setPC (s.pc + signExtend21 2408)) configureJ := by
    simp only [configureJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have g := pre.env
  have idx : (s.getReg .x19).toNat = i.val := by
    rw [pre.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := g.idx;have : i.val < 16777216 := i.isLt;omega)]
  let v := (seq (s.setPC (s.pc + signExtend21 2408)) configureJ).setPC
    ((seq (s.setPC (s.pc + signExtend21 2408)) configureJ).pc + signExtend21 2094728)
  have srcv : v.getReg .x10 = bv (firstSource i) := by
    change (s.getReg .x19 &&& signExtend12 4032) * s.getReg .x29 + s.getReg .x31 +
      (((s.getReg .x19 + signExtend12 64) >>> (7 : Nat)) <<< (16 : Nat)) = _
    rw [k.x29,k.x31,holeOff g.idx,rowSource g.idx,idx]
    rfl
  have pa : groupBase i 32 = firstParent i := by unfold groupBase firstParent;omega
  have c := stream.cursor
  have src := stored.first_inputs o i
  rw [← pa] at src
  have cut : FixedCut o s (1+(configureJ.length+1)) (1+(price configureJ+1)) (0+(0+0))
      (fun t => At 2834 t ∧ t = (seq (s.setPC (s.pc + signExtend21 2408)) configureJ).setPC
        ((seq (s.setPC (s.pc + signExtend21 2408)) configureJ).pc + signExtend21 2094728)) := by
    refine (fixedJumpB o (q := 3429) (off := 2408) pc (by decide +kernel) (by decide +kernel)).bind ?_
    rintro _ ⟨p1,rfl⟩
    refine (fixedStraight p1 configure_code ok).bind ?_
    rintro _ ⟨p2,rfl⟩
    exact fixedJumpB o (q := 2834) (off := 2094728) p2 (by decide +kernel) (by decide +kernel)
  apply cut.reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil]
  have tagv : v.getReg .x5 = 0 := g.tag
  refine ⟨pt,⟨⟨⟨⟨g.tag,g.trap,g.pairs,g.idx⟩,pre.idx⟩,⟨g.tag,g.trap,g.idx,rfl,rfl,?_,?_⟩,
    firstSource i,_,row_any (firstSource i) 2048 (s := v) tagv srcv rfl ?_ rfl,src⟩,⟨k.1,k.2.1,k.2.2⟩⟩,
    ⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
  all_goals
    simp (disch := decide) only [v,seq,configureJ,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      show s.getReg .x0 = 0#64 from rfl]
    decide

theorem prepare_stage {lag : Nat} (o : Oracle) (td : TD) (i : Index) {x y p n : Nat}
    (cov : covers p prepJ = true) (size : n ≤ 16) (nlo : 16 ≤ n) (al : x%8=0)
    (adj : x+64*n=y) (lim : y ≤ 8192) :
    Stage lag lag o td (Layer td o i x (2*n)) (Config td o i y n 64 5) p (p+2) [] := by
  intro s b fs pc pre stored stream room
  have ok : linearOK s prepJ := by
    simp only [prepJ,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have h : Ready x y s := by rw [← adj,show x+64*n=x+32*(2*n) by omega]; exact pre.ready
  have X : s.getReg .x26 + signExtend12 0 = bv x := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.base]
  have Y : s.getReg .x12 + signExtend12 0 = bv y := by rw [show signExtend12 0=0#64 by rfl,BitVec.add_zero,h.dst]
  have N : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n) = bv n := by
    rw [smallOff (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]
  have ch := pre.pick
  have row := pre.row
  rw [show groupBase i (2*n)=2*groupBase i n by unfold groupBase; ring] at row
  have lt : i.val < 16777216 := i.isLt
  have lo := Nat.mul_le_mul (show 262144 ≤ 262144+i.val/64 by omega) nlo
  have hi := Nat.mul_le_mul (show 262144+i.val/64 ≤ 524287 by omega) size
  have ins := row.inputs al adj lim (by unfold groupBase;omega)
    (by unfold groupBase;have : LENGTH=16777216 := rfl;omega)
  have c := stream.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  rw [List.append_nil]
  exact ⟨pt,⟨⟨⟨h.tag,h.trap,ch.env.pairs,h.idx⟩,ch.idx⟩,⟨h.tag,h.trap,h.idx,h.bytes,h.kind,Y,h.dst⟩,
    x,_,row_any _ _ h.tag X h.bytes h.dst h.kind,ins⟩,⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ _ _ => rfl⟩,stream.fast,stream.slow,stream.carry,c.fast,c.slow,c.used⟩
end C20B
