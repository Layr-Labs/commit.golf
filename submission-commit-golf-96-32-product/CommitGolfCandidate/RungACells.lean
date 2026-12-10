import CommitGolfCandidate.RungACellFacts
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open S4.Machine (W Code Runs)
open R4b (NRegs Agree)
open Late (pcAt levelCount nodeAddress)

private theorem compareLt {a b : Nat} (ha:a<2^64) (hb:b<2^64) : (W a).ult (W b)=decide (a<b) := by
  simp only [BitVec.ult,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
theorem branchLT (o : Oracle) (s : MachineState) (p endPC a b : Nat) (ra rb : Reg) (pc:s.pc=pcAt p)
    (space:p<Code.opening.count) (word:S4.Machine.stands .opening p (.BLTU ra rb 8))
    (far:S4.Machine.directs .opening (p+1) endPC) (left:s.getReg ra=W a) (right:s.getReg rb=W b)
    (ha:a<2^64) (hb:b<2^64) :
    let cost:=if a<b then 1 else 2
    let t:=s.setPC (pcAt (if a<b then p+2 else endPC))
    DetRun o image s cost t cost 0 := by
  have jump : s.pc+signExtend13 8=pcAt (p+2):=by
    rw [pc];change W (4096+4*p)+W 8=W _;rw [←BitVec.ofNat_add];exact congrArg W (by omega)
  have inc:s.pc+4=pcAt (p+1):=(congrArg (·+4) pc).trans (Late.pc_succ _).symm
  have f:=(S4.Machine.fetched .opening p space s pc).trans (S4.Machine.stood word)
  by_cases touch:a<b
  · simp only [if_pos touch]
    apply DetRun.step1 f
    change some (if (s.getReg ra).ult (s.getReg rb) then _ else _)=_
    rw [left,right,compareLt ha hb,decide_eq_true touch,if_pos (rfl : true=true),jump]
  · simp only [if_neg touch]
    let u:=s.setPC (pcAt (p+1))
    have one:DetRun o image s 1 u 1 0:=by
      apply DetRun.step1 f
      change some (if (s.getReg ra).ult (s.getReg rb) then _ else _)=_
      rw [left,right,compareLt ha hb,decide_eq_false touch,if_neg (by decide : ¬false=true),inc]
    exact one.trans (liftRun o (S4.Machine.jump .opening (p+1) endPC u rfl far))

def keepCell (g h n : Nat) := decide (baseIndex g h+n<levelCount h)
def cellSteps (g h n : Nat) := if keepCell g h n then 4+hashLength h else 3
def cellCycles (g h n : Nat) := if keepCell g h n then 4+hashCycles h else 3
def cellCalls (g h n : Nat) := if keepCell g h n then 1 else 0
def sumN (f : Nat→Nat) : Nat→Nat | 0=>0 | n+1=>sumN f n+f n
end CommitGolfCandidate.RungA
