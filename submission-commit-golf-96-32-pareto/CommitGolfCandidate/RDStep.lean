import CommitGolfCandidate.RDHash
import CommitGolfCandidate.RDQuery
import CommitGolfCandidate.RDClear
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
open RungA.Kernel (Write Assigned Stable stableReg setPointer)
attribute [local irreducible] execute readBuffer writeBits R4.DetRun
def imm5 (g off : Nat) : BitVec 12 := BitVec.ofNat 12 (96*g+off+2160)
/-- Only message centers and invariant offsets may use the indexed form.
    Check the displacement modulo 2^64, just as for immediate ports. -/
def indexOK (base delta : Reg) (neg : Bool) (off : Nat) : Bool :=
  match origin base, origin delta with
  | some a, some b => decide (a.space = .msg ∧ b.space = .mem ∧
      Z a.off + (if neg then -Z b.off else Z b.off) = Z off)
  | _, _ => false

def indexOp (base delta : Reg) (neg : Bool) : Instr :=
  if neg then .SUB .x10 base delta else .ADD .x10 base delta

/-- Validate an outer-stripe displacement relative to the current row cursor. -/
def rowIndexOK (center : Nat) (delta : Reg) (neg : Bool) (off : Nat) : Bool :=
  match origin delta with
  | some b => decide (b.space = .mem ∧ Z center + (if neg then -Z b.off else Z b.off) = Z off)
  | none => false

def rowIndexOp (rd delta : Reg) (neg : Bool) : Instr :=
  if neg then .SUB rd .x24 delta else .ADD rd .x24 delta

def viaImm (a b : Nat) := BitVec.ofNat 12 (b+4096-a)

/-- Each pair of registers reaches the two possible restart offsets, 5640
    and 6408, reflected around 6024 on opposite sides of the cursor. -/
def regK1 (off : Nat) : Reg := if off = 5640 then .x17 else .x9
def regK2 (off : Nat) : Reg := if off = 5640 then .x16 else .x26
def regK3 (off : Nat) : Reg := if off = 5640 then .x15 else .x3
def regK4 (off : Nat) : Reg := if off = 5640 then .x31 else .x2
def entryOp (src : Bool) (j off : Nat) : Instr :=
  let rd:=if src then Reg.x10 else Reg.x12
  match rowPhase j with
  | 0 => rowIndexOp rd (regK4 off) true
  | 1 => rowIndexOp rd (regK3 off) true
  | 2 => rowIndexOp rd (regK2 off) true
  | 3 => rowIndexOp rd (regK1 off) true
  | 4 => .ADDI rd .x24 (viaImm 6024 off)
  | 5 => rowIndexOp rd (regK1 (12048-off)) false
  | 6 => rowIndexOp rd (regK2 (12048-off)) false
  | 7 => rowIndexOp rd (regK3 (12048-off)) false
  | _ => rowIndexOp rd (regK4 (12048-off)) false

def entryOK (count k : Nat) (_far : Bool) (off : Nat) : Bool :=
  decide (k<2) &&
  (decide (Z 41352 + signExtend12 (viaImm 6024 off) = Z (35328+off)) &&
  (decide (count=64) ||
    (rowIndexOK 41352 (regK4 off) true off &&
    (rowIndexOK 41352 (regK3 off) true (8832+off) &&
    (rowIndexOK 41352 (regK2 off) true (17664+off) &&
    (rowIndexOK 41352 (regK1 off) true (26496+off) &&
    (rowIndexOK 41352 (regK1 (12048-off)) false (44160+off) &&
    (rowIndexOK 41352 (regK2 (12048-off)) false (52992+off) &&
    (rowIndexOK 41352 (regK3 (12048-off)) false (61824+off) &&
     rowIndexOK 41352 (regK4 (12048-off)) false (70656+off))))))))))

def turnSrc : Nat → Addr
 | 0 => ⟨.msg,10560⟩ | 1 => ⟨.rows,5640⟩ | _ => ⟨.l5,0⟩
def turnOps (j k : Nat) : List Instr :=
  if k=0 then [.ADD .x23 .x10 .x15]
  else if k=1 then (if rowPhase j=8 then [.ADD .x24 .x10 .x19] else [])
  else if j%42=41 then [.ADDI .x29 .x10 2032] else []
def turnCharge (j : Nat) := (turnOps j 1).length + (turnOps j 2).length
def bodySteps (j : Nat) := 1008 + turnCharge j

/-- The tile stride is three times 8192. The low 13 bits of the message
    origin are always 576. These four starts reuse existing hop registers. -/
inductive BitStart | or4 | xor7 | xor4 | or1 deriving DecidableEq, Repr
def BitStart.off : BitStart → Nat
  | .or4 => 19264 | .xor7 => 19520 | .xor4 => 18752 | .or1 => 16960
def BitStart.op : BitStart → Instr
  | .or4 => .OR .x10 .x23 .x4
  | .xor7 => .XOR .x10 .x23 .x7
  | .xor4 => .XOR .x10 .x23 .x4
  | .or1 => .OR .x10 .x23 .x1

inductive Action
 | bitStart (b : BitStart)
 | ptr (src : Bool) (p : Port)
 | index (base delta : Reg) (neg : Bool) (off : Nat)
 | ptr5 (src : Bool) (off : Nat)
 | hop (delta : Reg) (neg : Bool) (prior off : Nat)
 | entry (src : Bool) (off : Nat)
 | turn (k : Nat)
 | rowVia (src fromSrc : Bool) (prior off : Nat)
 | hash (q : Query) (src dst : Addr)
 | clear (useSrc : Bool) (base : Addr) (off : Nat)
 | chain (prev next : Nat)
 deriving DecidableEq,Repr
def Action.ops (j : Nat) : Action→List Instr
 | .ptr b p=>[.ADDI (if b then .x10 else .x12) p.reg p.imm]
 | .bitStart b=>[b.op]
 | .index a b neg _=>[indexOp a b neg]
 | .ptr5 b off=>[.ADDI (if b then .x10 else .x12) .x29 (imm5 (j%42) off)]
 | .entry src off=>[entryOp src j off]
 | .turn k=>turnOps j k
 | .hop delta neg ..=>[indexOp .x10 delta neg]
 | .rowVia b fromSrc a off=>[.ADDI (if b then .x10 else .x12) (if fromSrc then .x10 else .x12) (viaImm a off)]
 | .hash q _ _=>hashOps q
 | .clear b _ off=>clears (if b then .x10 else .x0) off
 | .chain a b=>[.ADDI .x10 .x10 (BitVec.ofNat 12 (b+4096-a))]
def Action.turnIndex : Action→Option Nat
 | .turn k=>some k | _=>none
def Action.out : Action→Option Fact
 | .bitStart _ | .turn _=>none | .ptr ..=>none | .index ..=>none | .ptr5 ..=>none | .entry .. | .hop .. | .rowVia ..=>none | .hash q _ a=>some ⟨a,q.output⟩ | .clear _ a off=>some ⟨a.next off,.zero32⟩ | .chain ..=>none
def Action.costQ : Action→Nat | .hash ..=>1 | _=>0
structure Frame where
  src : Option Addr
  dst : Option Addr
  facts : List Fact
  stage : Nat
def Action.next (a : Action) (f : Frame) : Frame := match a with
 | .ptr true p=>{f with src:=some p.dest} | .ptr false p=>{f with dst:=some p.dest}
 | .bitStart b=>{f with src:=some ⟨.msg,b.off⟩}
 | .index _ _ _ off=>{f with src:=some ⟨.msg,off⟩}
 | .ptr5 true off=>{f with src:=some ⟨.l5,off⟩} | .ptr5 false off=>{f with dst:=some ⟨.l5,off⟩}
 | .hop _ _ _ off=>{f with src:=some ⟨.msg,off⟩}
 | .turn k=>{f with stage:=k+1}
 | .entry true off=>{f with src:=some ⟨.rows,off⟩}
 | .entry false off=>{f with dst:=some ⟨.rows,off⟩}
 | .rowVia true _ _ off=>{f with src:=some ⟨.rows,off⟩} | .rowVia false _ _ off=>{f with dst:=some ⟨.rows,off⟩}
 | .hash q _ d=>{f with src:=(if q.narrow then none else f.src),facts:=⟨d,q.output⟩::f.facts}
 | .clear _ base off=>{f with facts:=⟨base.next off,.zero32⟩::f.facts}
 | .chain _ b=>{f with src:=some ⟨.msg,b⟩}
def Action.ok (count : Nat) (far : Bool) (f : Frame) : Action→Bool
 | .ptr _ p=>p.ok && decide (f.stage=0 ∨ p.dest.space≠.msg)
 | .bitStart _=>decide (f.stage=0)
 | .index a b neg off=>indexOK a b neg off && decide (f.stage=0)
 | .ptr5 _ off=>decide (off≤32 ∧ f.stage≠3)
 | .hop delta neg a off=>match origin delta with
    | some b=>decide (f.src=some ⟨.msg,a⟩ ∧ b.space=.mem ∧ Z a+(if neg then -Z b.off else Z b.off)=Z off)
    | none=>false
 | .entry _ off=>entryOK count f.stage far off
 | .turn k=>decide (k≤2 ∧ f.stage=k ∧ f.src=some (turnSrc k))
 | .rowVia _ fromSrc a off=>decide ((if fromSrc then f.src else f.dst)=some ⟨.rows,a⟩ ∧
      Z a + signExtend12 (viaImm a off) = Z off)
 | .hash q a b=>decide (f.src=some a ∧ f.dst=some b ∧ Fits a 96 ∧ Fits b 32) && q.legal count && Good f.facts (q.needs count a)
 | .clear src a off=>decide (off+24<2048 ∧ Fits (a.next off) 32 ∧ (if src then f.src=some a else a=⟨.mem,0⟩))
 | .chain a b=>decide (f.src=some ⟨.msg,a⟩ ∧ b<a+2048 ∧ a≤b+2048)
theorem five_resolve (t off : Nat) (bo : off≤32) :
    Z (5335159072+4032*(t/42)+1936)+signExtend12 (imm5 (t%42) off)=Z ((Addr.mk .l5 off).atTile t) := by
  have split:t=42*(t/42)+t%42:=(Nat.div_add_mod t 42).symm
  have gl:t%42<42:=Nat.mod_lt _ (by decide)
  change _=Z (5335159072+96*t+off)
  unfold imm5
  by_cases big:1936≤96*(t%42)+off
  · have e:BitVec.ofNat 12 (96*(t%42)+off+2160)=BitVec.ofNat 12 (96*(t%42)+off-1936):=by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
    rw [e,add_signExtend12_ofNat_small _ _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · have e:BitVec.ofNat 12 (96*(t%42)+off+2160)=BitVec.ofNat 12 (4096-(1936-(96*(t%42)+off))):=by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
    rw [e,add_signExtend12_neg' _ _ (by omega) (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
/-- A chained message pointer: `x10` moves by `b-a` inside the tile's message area. -/
theorem chain_resolve (t a b : Nat) (up:b<a+2048) (down:a≤b+2048) :
    Z ((Addr.mk .msg a).atTile t)+signExtend12 (BitVec.ofNat 12 (b+4096-a))=Z ((Addr.mk .msg b).atTile t) := by
  change Z (4096+24576*t+a)+_=Z (4096+24576*t+b)
  by_cases big:a≤b
  · have e:BitVec.ofNat 12 (b+4096-a)=BitVec.ofNat 12 (b-a):=by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
    rw [e,add_signExtend12_ofNat_small _ _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · have e:BitVec.ofNat 12 (b+4096-a)=BitVec.ofNat 12 (4096-(a-b)):=by
      apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat];omega
    rw [e,add_signExtend12_neg' _ _ (by omega) (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
def AtPort (v : Option Addr) (tile : Nat) (s : MachineState) (r : Reg) := ∀ a,v=some a → s.getReg r=Z (a.atTile tile)
structure Sound (o : Oracle) (d : Inputs) (t : Nat) (f : Frame) (s : MachineState) : Prop where
  fixed : Fixed t s f.stage
  src : AtPort f.src t s .x10
  dst : AtPort f.dst t s .x12
  data : Live o.compression d t s f.facts
def Protect (tile : Nat) (w : List Fact) (s u : MachineState) :=
  ∀ a n,a+n≤2^64 → (∀ f∈w,Apart a n (f.addr.atTile tile) f.value.width) → readBuffer u a n=readBuffer s a n

/-- Both register forms assign the same symbolic message port as ADDI and
    preserve x12 and every other register. No extra load or oracle call. -/
private theorem indexStep (o : Oracle) (s : MachineState) (t p : Nat) (base delta : Reg)
    (neg : Bool) (off : Nat) {k : Nat} (fx : Fixed t s k) (ok : indexOK base delta neg off = true) (early : k=0)
    (site : Site p (indexOp base delta neg)) (pc : s.pc = pcAt p) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt (p+1) ∧ u.mem = s.mem ∧
      u.getReg .x10 = Z ((Addr.mk .msg off).atTile t) ∧
      ∀ r, Reg.x10 ≠ r → u.getReg r = s.getReg r := by
  unfold indexOK at ok
  split at ok
  next a b ha hb =>
    obtain ⟨space, fixed, value⟩ := of_decide_eq_true ok
    have eqn : s.getReg base + (if neg then -s.getReg delta else s.getReg delta) =
        Z ((Addr.mk .msg off).atTile t) := by
      rw [fx.origin _ _ ha, fx.origin _ _ hb]
      simp only [staged, early, true_or, if_true, Addr.atTile, space, fixed, Nat.zero_add, Z, BitVec.ofNat_add, BitVec.add_assoc] at value ⊢
      rw [value]
    refine ⟨execInstrBr s (indexOp base delta neg), ?_, ?_, ?_, ?_, ?_⟩
    · cases neg <;> exact DetRun.step1 (site s pc) rfl rfl
    · cases neg <;> exact pc_step_idx s p pc
    · cases neg <;> rfl
    · cases neg with
      | false => exact eqn
      | true =>
        change s.getReg base - s.getReg delta = _
        rw [BitVec.sub_eq_add_neg]; exact eqn
    · intro r ne; cases neg <;> exact MachineState.getReg_setReg_ne _ _ _ _ ne
  next => contradiction

/-- Splitting at the invariant low bits makes the bitwise addressing proof
    independent of the tile number. In particular no carry enters bit 13. -/
private theorem msgBits (t n : Nat) (_bt : t ≤ 174762) (hn : n < 8192) :
    Z (4096 + 24576*t + (12288+n)) =
      (BitVec.ofNat 51 (2+3*t) ++ BitVec.ofNat 13 n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  simp only [Z, BitVec.toNat_ofNat]
  omega

private theorem bitStep (o : Oracle) (s : MachineState) (t p : Nat) (b : BitStart)
    (bt : t ≤ 174762) (fx : Fixed t s 0) (site : Site p b.op) (pc : s.pc = pcAt p) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt (p+1) ∧ u.mem = s.mem ∧
      u.getReg .x10 = Z ((Addr.mk .msg b.off).atTile t) ∧
      ∀ r, Reg.x10 ≠ r → u.getReg r = s.getReg r := by
  refine ⟨execInstrBr s b.op, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> exact DetRun.step1 (site s pc) rfl rfl
  · cases b <;> exact pc_step_idx s p pc
  · cases b <;> rfl
  · have cur : s.getReg .x23 = (BitVec.ofNat 51 (2+3*t) ++ BitVec.ofNat 13 576) :=
      (fx.origin .x23 ⟨.msg,12864⟩ rfl).trans (msgBits t 576 bt (by decide))
    cases b with
    | or4 =>
      have delta : s.getReg .x4 = (0#51 ++ BitVec.ofNat 13 6912) :=
        (show s.getReg .x4 = Z 6912 from fx.origin .x4 ⟨.mem,6912⟩ rfl).trans (by decide)
      change s.getReg .x23 ||| s.getReg .x4 = _
      rw [cur, delta, BitVec.or_append, BitVec.or_zero]
      exact (msgBits t 6976 bt (by decide)).symm
    | xor7 =>
      have delta : s.getReg .x7 = (0#51 ++ BitVec.ofNat 13 7680) :=
        (show s.getReg .x7 = Z 7680 from fx.origin .x7 ⟨.mem,7680⟩ rfl).trans (by decide)
      change s.getReg .x23 ^^^ s.getReg .x7 = _
      rw [cur, delta, BitVec.xor_append, BitVec.xor_zero]
      exact (msgBits t 7232 bt (by decide)).symm
    | xor4 =>
      have delta : s.getReg .x4 = (0#51 ++ BitVec.ofNat 13 6912) :=
        (show s.getReg .x4 = Z 6912 from fx.origin .x4 ⟨.mem,6912⟩ rfl).trans (by decide)
      change s.getReg .x23 ^^^ s.getReg .x4 = _
      rw [cur, delta, BitVec.xor_append, BitVec.xor_zero]
      exact (msgBits t 6464 bt (by decide)).symm
    | or1 =>
      have delta : s.getReg .x1 = (0#51 ++ BitVec.ofNat 13 4608) :=
        (show s.getReg .x1 = Z 4608 from fx.origin .x1 ⟨.mem,4608⟩ rfl).trans (by decide)
      change s.getReg .x23 ||| s.getReg .x1 = _
      rw [cur, delta, BitVec.or_append, BitVec.or_zero]
      exact (msgBits t 4672 bt (by decide)).symm
  · intro r ne; cases b <;> exact MachineState.getReg_setReg_ne _ _ _ _ ne

private theorem rowIndexStep (o : Oracle) (s : MachineState) (rd : Reg) (nz : rd≠.x0) (t p : Nat) (delta : Reg)
    (neg : Bool) (off : Nat) {k : Nat} (fx : Fixed t s k) (base center : Nat)
    (cur : rowCursor t k=base+center) (ok : rowIndexOK center delta neg off = true)
    (site : Site p (rowIndexOp rd delta neg)) (pc : s.pc = pcAt p) :
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt (p+1) ∧ u.mem = s.mem ∧
      u.getReg rd = Z (base+off) ∧
      ∀ r, rd ≠ r → u.getReg r = s.getReg r := by
  unfold rowIndexOK at ok
  split at ok
  next b hb =>
    obtain ⟨fixed, value⟩ := of_decide_eq_true ok
    have eqn : s.getReg .x24 + (if neg then -s.getReg delta else s.getReg delta) =
        Z (base+off) := by
      rw [fx.cursor, cur, fx.origin _ _ hb]
      simp only [staged, fixed, ite_self, Addr.atTile, Nat.zero_add, Z, BitVec.ofNat_add, BitVec.add_assoc] at value ⊢
      rw [value]
    refine ⟨execInstrBr s (rowIndexOp rd delta neg), ?_, ?_, ?_, ?_, ?_⟩
    · cases neg <;> exact DetRun.step1 (site s pc) rfl rfl
    · cases neg <;> exact pc_step_idx s p pc
    · cases neg <;> cases rd <;> rfl
    · cases neg with
      | false =>
        change (s.setReg rd _).getReg rd = _
        exact (MachineState.getReg_setReg_eq nz).trans eqn
      | true =>
        change (s.setReg rd _).getReg rd = _
        rw [MachineState.getReg_setReg_eq nz]
        change s.getReg .x24 - s.getReg delta = _
        rw [BitVec.sub_eq_add_neg]; exact eqn
    · intro r ne; cases neg <;> exact MachineState.getReg_setReg_ne _ _ _ _ ne
  next => contradiction

private theorem entryStep (o : Oracle) (s : MachineState) (src : Bool) (t p off : Nat)
    {k count : Nat} (fx : Fixed t s k) (rag : count=64 → t=174762)
    (ok : entryOK count k (farSide (t%126)) off = true)
    (site : Site p (entryOp src (t%126) off)) (pc : s.pc = pcAt p) :
    let rd:=if src then Reg.x10 else Reg.x12
    ∃ u, MRun o s 1 u 1 0 ∧ u.pc = pcAt (p+1) ∧ u.mem = s.mem ∧
      u.getReg rd = Z ((Addr.mk .rows off).atTile t) ∧
      ∀ r, rd ≠ r → u.getReg r = s.getReg r := by
  intro rd
  have nz : rd≠.x0 := by unfold rd; split <;> decide
  obtain ⟨early,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mid,outer⟩ := Bool.and_eq_true_iff.mp rest
  have bk : k<2 := of_decide_eq_true early
  let base := rowOrigin t
  have cur : rowCursor t k=base+41352 := by rw [rowCursor,if_pos bk];rfl
  have small : rowPhase (t%126)<9 := Nat.mod_lt _ (by decide)
  have atRow : (Addr.mk .rows off).atTile t=base+(8832*rowPhase (t%126)+off) := by
    change 5905584160+8832*t+off=_
    dsimp only [base,rowOrigin]; omega
  have reg : rowPhase (t%126)≠4 → count≠64 := by
    intro ne e;apply ne;rw [rag e];rfl
  rw [atRow]
  dsimp only [entryOp] at site
  rcases (show rowPhase (t%126)=0 ∨ rowPhase (t%126)=1 ∨ rowPhase (t%126)=2 ∨ rowPhase (t%126)=3 ∨ rowPhase (t%126)=4 ∨ rowPhase (t%126)=5 ∨ rowPhase (t%126)=6 ∨ rowPhase (t%126)=7 ∨ rowPhase (t%126)=8 by omega) with h|h|h|h|h|h|h|h|h
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢; simp only [Nat.mul_zero,Nat.zero_add]
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢; simp only [Nat.mul_one]
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.2.1 site pc
  · rw [h] at site ⊢
    have v:=of_decide_eq_true mid
    have eq : s.getReg .x24+signExtend12 (viaImm 6024 off)=Z (base+(35328+off)) := by
      rw [fx.cursor,cur]
      simp only [Z,BitVec.ofNat_add,BitVec.add_assoc] at v ⊢
      rw [v]
    exact setPointer o s p rd .x24 _ _ nz site pc eq
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.2.2.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.2.2.2.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.2.2.2.2.1 site pc
  · have ne64 := reg (by omega)
    simp only [ne64, decide_false, Bool.false_or, Bool.and_eq_true_iff] at outer
    rw [h] at site ⊢
    exact rowIndexStep o s rd nz t p _ _ _ fx base 41352 cur outer.2.2.2.2.2.2.2 site pc

private theorem nextPhase (t : Nat) :
    rowPhase ((t+1)%126) = (if rowPhase (t%126)=8 then 0 else rowPhase (t%126)+1) := by
  rw [show (t+1)%126 = (t%126+1)%126 by omega]
  exact (show ∀ n : Fin 126, rowPhase ((n.val+1)%126)=(if rowPhase n.val=8 then 0 else rowPhase n.val+1) by decide) ⟨t%126,by omega⟩

private theorem rowTurn (o : Oracle) (s : MachineState) (t p k : Nat)
    (fx : Fixed t s k) (ne : k≠0) (delta : Reg)
    (row : s.getReg .x10+s.getReg delta=Z (rowCursor t (k+1)))
    (five : fiveCursor t k=fiveCursor t (k+1))
    (site : Site p (.ADD .x24 .x10 delta)) (pc : s.pc=pcAt p) :
    ∃ u,MRun o s 1 u 1 0 ∧ u.pc=pcAt (p+1) ∧ u.mem=s.mem ∧ Fixed t u (k+1) ∧
      u.getReg .x10=s.getReg .x10 ∧ u.getReg .x12=s.getReg .x12 := by
  let u:=execInstrBr s (.ADD .x24 .x10 delta)
  have regs (r : Reg) (ne:r≠.x24) : u.getReg r=s.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ ne.symm
  have fy : u.getReg .x29=Z (fiveCursor t (k+1)) := by rw [regs .x29 (by decide),fx.five,five]
  exact ⟨u,DetRun.step1 (site s pc) rfl rfl,pc_step_idx s p pc,rfl,
    fx.recenter (fun q _ ne _=>regs q ne) (by omega) fy row,regs _ (by decide),regs _ (by decide)⟩

private theorem runTurn (o : Oracle) (s : MachineState) (t p k : Nat)
    (fx : Fixed t s k) (small : k≤2) (src : s.getReg .x10=Z ((turnSrc k).atTile t))
    (site : listed p (turnOps (t%126) k)) (pc : s.pc=pcAt p) :
    let n := (turnOps (t%126) k).length
    ∃ u,MRun o s n u n 0 ∧ u.pc=pcAt (p+n) ∧ u.mem=s.mem ∧ Fixed t u (k+1) ∧
      u.getReg .x10=s.getReg .x10 ∧ u.getReg .x12=s.getReg .x12 := by
  dsimp only
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · let u := execInstrBr s (.ADD .x23 .x10 .x15)
    have regs (r : Reg) (ne:r≠.x23) : u.getReg r=s.getReg r := MachineState.getReg_setReg_ne _ _ _ _ ne.symm
    have inc : u.getReg .x23=Z (4096+24576*(t+1)+12864) := by
      change s.getReg .x10+s.getReg .x15=_
      have delta : s.getReg .x15=Z 26880:=fx.origin _ ⟨.mem,26880⟩ rfl
      change s.getReg .x10=Z (4096+24576*t+10560) at src
      rw [src,delta]
      exact (BitVec.ofNat_add ..).symm.trans (congrArg Z (by omega))
    have fixed : Fixed t u 1 := by
      refine ⟨⟨(regs _ (by decide)).trans fx.env.mode,(regs _ (by decide)).trans fx.env.kind,
        (regs _ (by decide)).trans fx.env.width⟩,?_,(regs _ (by decide)).trans fx.mask,
        (regs _ (by decide)).trans fx.five,(regs _ (by decide)).trans fx.cursor⟩
      intro r a v
      cases r <;> cases v <;> first | exact inc | exact (regs _ (by decide)).trans (fx.origin _ _ rfl)
    have op : Site p (.ADD .x23 .x10 .x15) := listHere site 0 (by simp [turnOps])
    exact ⟨u,DetRun.step1 (op s pc) rfl rfl,pc_step_idx s p pc,rfl,fixed,regs _ (by decide),regs _ (by decide)⟩
  · change s.getReg .x10=Z (5905584160+8832*t+5640) at src
    by_cases hi : rowPhase (t%126)=8
    · have ops : turnOps (t%126) 1=[.ADD .x24 .x10 .x19] := by simp [turnOps,hi]
      rw [ops] at site ⊢
      have dst : s.getReg .x10+s.getReg .x19=Z (rowCursor t (1+1)) := by
        have delta : s.getReg .x19=Z 44544:=fx.origin _ ⟨.mem,44544⟩ rfl
        rw [src,delta]
        refine (BitVec.ofNat_add ..).symm.trans (congrArg Z ?_)
        change _=rowStart (t+1)
        rw [rowStart,rowOrigin,nextPhase,if_pos hi];omega
      exact rowTurn o s t p 1 fx (by decide) _ dst rfl (listHere site 0 (by decide)) pc
    · rw [show turnOps (t%126) 1=[] by simp [turnOps,hi]]
      have same : rowCursor t 2=rowCursor t 1 := by
        change rowStart (t+1)=rowStart t
        unfold rowStart rowOrigin
        rw [nextPhase,if_neg hi]
        have small : rowPhase (t%126)<9 := Nat.mod_lt _ (by decide)
        omega
      exact ⟨s,DetRun.refl o _ s,pc,rfl,fx.recenter (fun _ _ _ _=>rfl) (by decide) fx.five
        (by change s.getReg .x24=Z (rowCursor t 2); rw [same]; exact fx.cursor),rfl,rfl⟩
  · have m42 : t%126%42=t%42:=by omega
    by_cases edge:t%42=41
    · have ops : turnOps (t%126) 2=[.ADDI .x29 .x10 2032] := by simp [turnOps,m42,edge]
      rw [ops] at site ⊢
      have eqv : s.getReg .x10+signExtend12 2032=Z (fiveCursor t (2+1)) := by
        change s.getReg .x10=Z (5335159072+96*t+0) at src
        rw [src,show signExtend12 2032=Z 2032 by decide]
        refine (BitVec.ofNat_add ..).symm.trans (congrArg Z ?_)
        change _=5335159072+4032*((t+1)/42)+1936
        omega
      obtain ⟨u,go,ip,mem,five,regs⟩:=setPointer o s p .x29 .x10 2032 _ (by decide)
        (listHere site 0 (by decide)) pc eqv
      exact ⟨u,go,ip,mem,fx.recenter (fun r _ _ h=>regs r h.symm) (by decide) five
        ((regs _ (by decide)).trans fx.cursor),regs _ (by decide),regs _ (by decide)⟩
    · rw [show turnOps (t%126) 2=[] by simp [turnOps,m42,edge]]
      have same : fiveCursor t (2+1)=fiveCursor t 2 := by
        change fiveStart (t+1)=fiveStart t
        unfold fiveStart; rw [show (t+1)/42=t/42 by omega]
      exact ⟨s,DetRun.refl o _ s,pc,rfl,fx.recenter (fun _ _ _ _=>rfl) (by decide)
        (by rw [same];exact fx.five) fx.cursor,rfl,rfl⟩

theorem applyOne (o : Oracle) (d : Inputs) (t : Nat) (bt:t≤174762) (rag:d.count=64 → t=174762) (f : Frame) (s : MachineState)
    (st : Sound o d t f s) (i : Action) (valid:i.ok d.count (farSide (t%126)) f=true) (p : Nat) (site:listed p (i.ops (t%126))) (pc:s.pc=pcAt p) :
    ∃ u,MRun o s (i.ops (t%126)).length u ((i.ops (t%126)).length+7*i.costQ) i.costQ ∧ u.pc=pcAt (p+(i.ops (t%126)).length) ∧
      Sound o d t (i.next f) u ∧ Protect t i.out.toList s u := by
  cases i with
  | ptr src port=>
    obtain ⟨ok,early⟩ := Bool.and_eq_true_iff.mp valid
    have eqv:=st.fixed.resolve port ok (of_decide_eq_true early)
    obtain ⟨u,go,ip,eqm,ok,regs⟩:=setPointer o s p (if src then .x10 else .x12) port.reg port.imm _ (by cases src <;> decide)
      (listHere site 0 (by simp [Action.ops])) pc eqv
    have stable : Stable s u:=by intro q h;apply regs;cases src <;> simp [stableReg] at h ⊢ <;> tauto
    refine ⟨u,go,ip,?_,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
    cases src with
    | false=>exact ⟨st.fixed.stable stable,fun a v=>(regs _ (by decide)).trans (st.src a v),fun a v=>Option.some.inj v ▸ ok,st.data.mem eqm⟩
    | true=>exact ⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),st.data.mem eqm⟩
  | bitStart b=>
    have fx : Fixed t s 0 := (of_decide_eq_true (show decide (f.stage=0) = true from valid)) ▸ st.fixed
    obtain ⟨u,go,ip,eqm,ok,regs⟩ := bitStep o s t p b bt fx
      (listHere site 0 (by simp [Action.ops])) pc
    have stable : Stable s u := fun q h => regs q h.1.symm
    exact ⟨u,go,ip,⟨st.fixed.stable stable,fun _ e=>Option.some.inj e ▸ ok,
      fun x e=>(regs _ (by decide)).trans (st.dst x e),st.data.mem eqm⟩,
      fun x n _ _=>readBuffer_of_mem_eq eqm x n⟩
  | index a b neg off=>
    obtain ⟨ok,early⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨u,go,ip,eqm,ok,regs⟩ := indexStep o s t p a b neg off st.fixed ok (of_decide_eq_true early)
      (listHere site 0 (by simp [Action.ops])) pc
    have stable : Stable s u := fun q h => regs q h.1.symm
    exact ⟨u,go,ip,⟨st.fixed.stable stable,fun _ e=>Option.some.inj e ▸ ok,
      fun x e=>(regs _ (by decide)).trans (st.dst x e),st.data.mem eqm⟩,
      fun x n _ _=>readBuffer_of_mem_eq eqm x n⟩
  | ptr5 src off=>
    obtain ⟨small,early⟩:=of_decide_eq_true valid
    have m42:(t%126)%42=t%42:=by omega
    have eqv:s.getReg .x29+signExtend12 (imm5 ((t%126)%42) off)=Z ((Addr.mk .l5 off).atTile t):=by
      rw [m42,st.fixed.five,fiveCursor,if_neg early];exact five_resolve t off small
    obtain ⟨u,go,ip,eqm,ok,regs⟩:=setPointer o s p (if src then .x10 else .x12) .x29 (imm5 ((t%126)%42) off) _ (by cases src <;> decide)
      (listHere site 0 (by simp [Action.ops])) pc eqv
    have stable : Stable s u:=by intro q h;apply regs;cases src <;> simp [stableReg] at h ⊢ <;> tauto
    refine ⟨u,go,ip,?_,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
    cases src with
    | false=>exact ⟨st.fixed.stable stable,fun a v=>(regs _ (by decide)).trans (st.src a v),fun a v=>Option.some.inj v ▸ ok,st.data.mem eqm⟩
    | true=>exact ⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),st.data.mem eqm⟩
  | hop delta neg a off=>
    change (match origin delta with
      | some b=>decide (f.src=some ⟨.msg,a⟩ ∧ b.space=.mem ∧ Z a+(if neg then -Z b.off else Z b.off)=Z off)
      | none=>false) = true at valid
    split at valid
    next b hb =>
      obtain ⟨src,mem,value⟩:=of_decide_eq_true valid
      have eqn : s.getReg .x10 + (if neg then -s.getReg delta else s.getReg delta) = Z ((Addr.mk .msg off).atTile t) := by
        rw [st.src _ src,st.fixed.origin _ _ hb]
        simp only [staged,mem,ite_self,Addr.atTile,Nat.zero_add,Z,BitVec.ofNat_add,BitVec.add_assoc] at value ⊢
        rw [value]
      let u:=execInstrBr s (indexOp .x10 delta neg)
      have op:Site p (indexOp .x10 delta neg):=listHere site 0 (by simp [Action.ops])
      have go:MRun o s 1 u 1 0:=by cases neg <;> exact DetRun.step1 (op s pc) rfl rfl
      have ip:u.pc=pcAt (p+1):=by cases neg <;> exact pc_step_idx s p pc
      have eqm:u.mem=s.mem:=by cases neg <;> rfl
      have ok:u.getReg .x10=Z ((Addr.mk .msg off).atTile t):=by
        cases neg with
        | false=>exact eqn
        | true=>change s.getReg .x10 - s.getReg delta = _;rw [BitVec.sub_eq_add_neg];exact eqn
      have regs (r : Reg) (ne:Reg.x10≠r):u.getReg r=s.getReg r:=by
        cases neg <;> exact MachineState.getReg_setReg_ne _ _ _ _ ne
      exact ⟨u,go,ip,⟨st.fixed.stable (fun q h=>regs q h.1.symm),fun _ e=>Option.some.inj e ▸ ok,
        fun x e=>(regs _ (by decide)).trans (st.dst x e),st.data.mem eqm⟩,
        fun x n _ _=>readBuffer_of_mem_eq eqm x n⟩
    next=>contradiction
  | turn k=>
    obtain ⟨small,stage,src⟩ := of_decide_eq_true valid
    have fx : Fixed t s k := by rw [← stage]; exact st.fixed
    obtain ⟨u,go,ip,mem,fy,x10,x12⟩ := runTurn o s t p k fx small (st.src _ src) site pc
    exact ⟨u,go,ip,⟨fy,fun a e=>x10.trans (st.src a e),fun a e=>x12.trans (st.dst a e),
      st.data.mem mem⟩,fun a n _ _=>readBuffer_of_mem_eq mem a n⟩
  | entry src off=>
    obtain ⟨u,go,ip,eqm,ok,regs⟩ := entryStep o s src t p off st.fixed rag valid
      (listHere site 0 (by simp [Action.ops])) pc
    have stable : Stable s u:=by intro q h;apply regs;cases src <;> simp [stableReg] at h ⊢ <;> tauto
    refine ⟨u,go,ip,?_,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
    cases src with
    | false=>exact ⟨st.fixed.stable stable,fun a v=>(regs _ (by decide)).trans (st.src a v),fun a v=>Option.some.inj v ▸ ok,st.data.mem eqm⟩
    | true=>exact ⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),st.data.mem eqm⟩
  | rowVia src fromSrc a off=>
    obtain ⟨live,delta⟩ := of_decide_eq_true valid
    have prior : s.getReg (if fromSrc then .x10 else .x12) = Z ((Addr.mk .rows a).atTile t) := by
      cases fromSrc with
      | true => exact st.src _ live
      | false => exact st.dst _ live
    have eqv : s.getReg (if fromSrc then .x10 else .x12) + signExtend12 (viaImm a off) =
        Z ((Addr.mk .rows off).atTile t) := by
      rw [prior]
      simp only [Addr.atTile, Z, BitVec.ofNat_add, BitVec.add_assoc] at delta ⊢
      rw [delta]
    obtain ⟨u,go,ip,eqm,ok,regs⟩:=setPointer o s p (if src then .x10 else .x12) (if fromSrc then .x10 else .x12) (viaImm a off) _ (by cases src <;> decide)
      (listHere site 0 (by simp [Action.ops])) pc eqv
    have stable : Stable s u:=by intro q h;apply regs;cases src <;> simp [stableReg] at h ⊢ <;> tauto
    refine ⟨u,go,ip,?_,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
    cases src with
    | false=>exact ⟨st.fixed.stable stable,fun a v=>(regs _ (by decide)).trans (st.src a v),fun a v=>Option.some.inj v ▸ ok,st.data.mem eqm⟩
    | true=>exact ⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),st.data.mem eqm⟩
  | hash q a b=>
    obtain ⟨prior,needs⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨checks,legal⟩:=Bool.and_eq_true_iff.mp prior
    obtain ⟨src,dst,af,bf⟩:=of_decide_eq_true checks
    obtain ⟨u,go,ip,fx,ptr,val,away,k10⟩:=runHash o s t p (a.atTile t) (b.atTile t) q st.fixed pc
      (st.src _ src) (st.dst _ dst) (inMemory a 96 t bt af).1 (inMemory _ _ _ bt af).2
      (inMemory b 32 t bt bf).1 (inMemory _ _ _ bt bf).2 site
    have actual : (Fact.mk b q.output).trueAt o.compression d t u:=by
      have v:=queryRead o.compression d t s a q legal (st.data.needs _ needs)
      cases q <;> apply BitVec.eq_of_toNat_eq <;> exact (congrArg BitVec.toNat val).trans v.symm
    have fit : (Fact.mk b q.output).fit:=by cases q <;> exact bf
    have unset : AtPort (if q.narrow then none else f.src) t u .x10 := by
      intro a e
      cases h:q.narrow with
      | false => rw [h] at e; exact (k10 h).trans (st.src a e)
      | true => rw [h] at e; cases e
    have keep : AtPort f.dst t u .x12 := by
      intro a e;rw [dst] at e;exact Option.some.inj e ▸ ptr
    have fr : MemPreservedOutside s u (b.atTile t) (b.atTile t+q.output.width) := by cases q <;> exact away
    refine ⟨u,go,ip,⟨fx,unset,keep,st.data.store bt _ fit (by cases q <;> rfl) actual fr⟩,?_⟩
    · intro a n fits dis
      apply away.readBuffer_eq fits
      have h:=dis ⟨b,q.output⟩ (by simp [Action.out])
      cases q <;> exact h
  | clear useSrc base off=>
    obtain ⟨small,fit,access⟩:=of_decide_eq_true valid
    let dest:=base.next off
    have reach : s.getReg (if useSrc then .x10 else .x0)=Z (base.atTile t):=by
      cases useSrc with
      | true=>exact st.src _ access
      | false=>change base=⟨.mem,0⟩ at access;subst base;rfl
    have loc (k : Nat) (bound:k<4) : s.getReg (if useSrc then .x10 else .x0)+signExtend12 (BitVec.ofNat 12 (off+8*k))=Z (dest.atTile t+8*k) := by
      rw [reach,add_signExtend12_ofNat_small _ _ (by omega)]
      exact congrArg Z (by dsimp [dest];rw [next_addr];omega)
    obtain ⟨u,go,ip,regs,fr,zero⟩:=clearDynamic o s p (dest.atTile t) off _ (inMemory _ 32 _ bt fit).2 (inMemory _ 32 _ bt fit).1 loc site pc
    have len : ((Action.clear useSrc base off).ops (t%126)).length=4 := by simp [Action.ops,clears]
    rw [len]
    refine ⟨u,go,ip,⟨st.fixed.stable (fun q _=>regs q),fun a h=>(regs _).trans (st.src a h),
      fun a h=>(regs _).trans (st.dst a h),st.data.store bt _ fit rfl zero fr⟩,?_⟩
    intro a n fits dis
    exact fr.readBuffer_eq fits (dis ⟨dest,.zero32⟩ (by simp [dest,Action.out]))
  | chain a b=>
    obtain ⟨src,up,down⟩:=of_decide_eq_true valid
    have eqv:s.getReg .x10+signExtend12 (BitVec.ofNat 12 (b+4096-a))=Z ((Addr.mk .msg b).atTile t):=by
      rw [st.src _ src];exact chain_resolve t a b up down
    obtain ⟨u,go,ip,eqm,ok,regs⟩:=setPointer o s p .x10 .x10 _ _ (by decide)
      (listHere site 0 (by simp [Action.ops])) pc eqv
    have stable : Stable s u:=by intro q h;apply regs;simp [stableReg] at h ⊢;tauto
    exact ⟨u,go,ip,⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),
      st.data.mem eqm⟩,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
end CommitGolfCandidate.RungD.Tile
