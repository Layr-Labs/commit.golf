import CommitGolfCandidate.R1bCheckRoute

namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open CommitGolfCandidate.R1b
open Machine (W byte proofBase Code Runs one stood)
open R1bPC (pcAt)

set_option maxRecDepth 8192

/-- Copy one of the two displaced payload bytes back after unpacking a partial packet. -/
private theorem copyPayloadByte (s : MachineState) (n src dst : Nat) (srcOff dstOff : BitVec 12)
    (room : n+1<Code.check.count) (pc : s.pc=pcAt n)
    (load : Machine.stands .check n (.LBU .x7 .x22 srcOff))
    (store : Machine.stands .check (n+1) (.SB .x22 .x7 dstOff))
    (source : s.getReg .x22+signExtend12 srcOff=W src) (sourceBound : src+1≤MEMORY_BYTES)
    (dest : s.getReg .x22+signExtend12 dstOff=W dst) (destBound : dst+1≤MEMORY_BYTES) :
    ∃ t, Runs .check s t 2 2 ∧ t.pc=pcAt (n+2) ∧
      Machine.Wrote s t dst 1 (fun _ => byte s src) ∧
      ∀ g, g≠.x7 → t.getReg g=s.getReg g := by
  let loaded := execInstrBr s (.LBU .x7 .x22 srcOff)
  have safe : accessValid (s.getReg .x22+signExtend12 srcOff) 1=true := by
    rw [source]; exact Machine.Safe.valid ⟨sourceBound,Nat.mod_one _⟩
  have first := one (c:=.check) (n:=n) (by omega) pc _ (stood load)
    (show ordinaryStep s _=some loaded by
      change (if accessValid _ 1 then some _ else none)=_
      rw [safe]; rfl)
  have nextPC : loaded.pc=pcAt (n+1) := (congrArg (·+4) pc).trans (R1bPC.pc_succ n).symm
  obtain ⟨second,endPC,regs,wrote⟩ := Machine.flagRun (c:=.check) (n:=n+1) (s:=loaded)
    (r:=.x22) (v:=.x7) room nextPC (stood store) dest destBound
  have val : (loaded.getReg .x7).truncate 8=byte s src := by
    change ((s.getByte (s.getReg .x22+signExtend12 srcOff)).zeroExtend 64).truncate 8=_
    rw [source]; exact (BitVec.setWidth_setWidth_of_le _ (by decide : 8≤64)).trans (BitVec.setWidth_eq _)
  rw [val] at wrote
  refine ⟨_,first.trans second,endPC,wrote,?_⟩
  intro reg other
  rw [regs]
  exact MachineState.getReg_setReg_ne _ _ _ _ other.symm

private abbrev preserved := [Reg.x11,.x13,.x14,.x15,.x16,.x17]

private theorem chooseRepair (s : MachineState) (pc : s.pc=pcAt 10633) (target : Nat)
    (taken : (if s.getReg .x6=s.getReg .x17 then pcAt 10633+signExtend13 20 else pcAt 10633+4)=pcAt target) :
    Runs .check s (s.setPC (pcAt target)) 1 1 := by
  apply one (c:=.check) (n:=10633) (by decide) pc (.BEQ .x6 .x17 20) (stood (by decide))
  by_cases cond : s.getReg .x6=s.getReg .x17 <;> simp [cond] at taken <;>
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,cond,pc,taken]

/-- The full packet already has all of its payload. Partial packets restore the
two displaced bytes, then both paths enter the ordinary wide checker. -/
theorem repairPacket (x : CheckInput) (s : MachineState)
    (size : x.proof.length=67616 ∨ x.proof.length=67615)
    (pc : s.pc=pcAt 6841) (tail : s.getReg .x22=W (proofBase+67616))
    (length : s.getReg .x17=67840 ↔ x.proof.length=67616)
    (decoded : ByteImage s {x with proof:=Carry.wide x.proof}) :
    ∃ t n, n≤9 ∧ Runs .check s t n n ∧ t.pc=pcAt 10624 ∧
      ByteImage t {x with proof:=Carry.decodedWide x.proof} ∧
      ∀ r, r∈preserved → t.getReg r=s.getReg r := by
  let start := s.setPC (pcAt 10631)
  let hi := execInstrBr start (.LUI .x6 17)
  let cmp := execInstrBr hi (.ADDI .x6 .x6 2304)
  have enter := checkJump s 6841 10631 15160 (by decide) pc (by decide) (by decide)
  have first := one (c:=.check) (n:=10631) (by decide) (show start.pc=pcAt 10631 from rfl)
    (.LUI .x6 17) (stood (by decide)) (show ordinaryStep start _=some hi from rfl)
  have second := one (c:=.check) (n:=10632) (by decide) (show hi.pc=pcAt 10632 from rfl)
    (.ADDI .x6 .x6 2304) (stood (by decide)) (show ordinaryStep hi _=some cmp from rfl)
  have startRun := (enter.trans first).trans second
  have eqv : cmp.getReg .x6=cmp.getReg .x17 ↔ x.proof.length=67616 := by
    change (69632#64 + signExtend12 2304 = s.getReg .x17) ↔ _
    rw [show 69632#64 + signExtend12 2304 = 67840 by decide]
    exact eq_comm.trans length
  have keepCmp (r : Reg) (hr : r∈preserved) : cmp.getReg r=s.getReg r := by
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  by_cases full : x.proof.length=67616
  · let out := cmp.setPC (pcAt 10638)
    have hop := chooseRepair cmp rfl 10638 (by rw [if_pos (eqv.mpr full)]; decide)
    have done := checkJump out 10638 10624 (BitVec.ofInt 21 (-56)) (by decide) rfl (by decide) (by decide)
    refine ⟨_,5,by decide,(startRun.trans hop).trans done,rfl,?_,?_⟩
    · change ByteImage s {x with proof:=Carry.decodedWide x.proof}
      simpa only [Carry.decodedWide,if_neg (show x.proof.length≠67615 by omega)] using decoded
    · intro r hr
      change ((cmp.setPC (pcAt 10638)).setPC (pcAt 10624)).getReg r=_
      simp only [MachineState.getReg_setPC]
      exact keepCmp r hr
  · have partialLen : x.proof.length=67615 := size.resolve_left full
    let move := cmp.setPC (pcAt 10634)
    have hop := chooseRepair cmp rfl 10634 (by rw [if_neg (mt eqv.mp full)]; decide)
    have base : move.getReg .x22=W (proofBase+67616) := tail
    obtain ⟨u,left,pcU,memU,regsU⟩ := copyPayloadByte move 10634 (proofBase+67836) (proofBase+67614)
      220 4094 (by decide) rfl (by decide) (by decide) (by rw [base]; decide) (by decide)
      (by rw [base]; decide) (by decide)
    have baseU : u.getReg .x22=W (proofBase+67616) := (regsU .x22 (by decide)).trans base
    obtain ⟨v,right,pcV,memV,regsV⟩ := copyPayloadByte u 10636 (proofBase+67837) (proofBase+67615)
      221 4095 (by decide) pcU (by decide) (by decide) (by rw [baseU]; decide) (by decide)
      (by rw [baseU]; decide) (by decide)
    have done := checkJump v 10638 10624 (BitVec.ofInt 21 (-56)) (by decide) pcV (by decide) (by decide)
    refine ⟨_,9,by decide,((((startRun.trans hop).trans left).trans right).trans done),rfl,?_,?_⟩
    · apply repairedImage x s _ partialLen decoded
      intro a bound
      change byte v a=_
      rw [memV a bound,memU a bound,memU (proofBase+67837) (by decide),
        if_neg (by decide : ¬(proofBase+67614≤proofBase+67837 ∧ proofBase+67837<proofBase+67614+1))]
      change (if _ then byte s (proofBase+67837) else if _ then byte s (proofBase+67836) else byte s a)=_
      split_ifs <;> first | rfl | omega
    · intro reg hr
      have other : reg≠.x7 := by
        simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change v.getReg reg=_
      rw [regsV reg other,regsU reg other]
      exact keepCmp reg hr

end TwoPermutationPrototype.Packed.Checker
