import CommitGolfCandidate.F64SetupRegFile
import CommitGolfCandidate.F64BVirtual
import CommitGolfCandidate.F64BInverse

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.PackedOpening TwoPermutationPrototype.RV64
open Prepass
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 100000
set_option pp.maxSteps 600
attribute [local irreducible] execute readBuffer

attribute [local irreducible] setupPrefix trapdoorOf honestYs

theorem transferEnd (s : Submission) (lay : Opening.OpeningLayout s)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0<ps.card)
    (par : Nat → BitVec 256 → BitVec 256 → BitVec 256) (post P : MachineState)
    (fix : Rebuilt .B par ps ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697)) post)
    (ys : Nat → Sampling.Block) (ended : PreEnd (ghost post) ps.card (preIdx ps) ys P) :
    PreEnd (setupPrefix (s.initialState .opening (trapdoorOf s post,ps)) 12) ps.card (preIdx ps) ys P := by
  let V:=setupPrefix (s.initialState .opening (trapdoorOf s post,ps)) 12
  have mem (w : Nat) (hw : w<2^33) : memoryView (ghost post) w=memoryView V w :=
    virtualMemory s lay td ps pos par post fix w hw
  have ready:=ghostReady s lay td ps pos par post fix
  refine ⟨ended.pc,ended.x27,?_,?_,?_,?_⟩
  · intro r a b c d e f g h i j k l m n q z
    rw [ended.keep r a b c d e f g h i j k l m n q z]
    have kept := fix.kept r (by simp [a,b,c,d,e,f,g,h,k,m,n,q,z])
    exact kept.trans (setupRegsEq s td _ ps pos r)
  · intro j hj t ht
    rw [ended.salt j hj t ht]
    simp only [listVal, dif_pos ht]
  · intro j hj t ht
    have small : preIdx ps j < 16777216 := ready.idxSmall j hj
    rw [ended.mate j hj t ht]
    simp only [listVal,dif_neg (show ¬2+t<2 by omega)]
    apply mem
    unfold mateWord Rw TDw
    split <;> omega
  · intro w wb hs hl hn hm
    exact (ended.frame w wb hs hl hn hm).trans (mem w wb)

theorem transferHonestYs (s : Submission) (lay : Opening.OpeningLayout s)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0<ps.card)
    (par : Nat → BitVec 256 → BitVec 256 → BitVec 256) (post : MachineState)
    (fix : Rebuilt .B par ps ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697)) post)
    (o : Oracle) :
    honestYs o (memoryView (ghost post)) (preIdx ps) =
    honestYs o (memoryView (setupPrefix (s.initialState .opening (trapdoorOf s post,ps)) 12)) (preIdx ps) := by
  funext j
  have small : preIdx ps j < 16777216 := by
    unfold preIdx;split
    · exact (Opening.sortedIndex ..).isLt
    · decide
  unfold honestYs
  apply congrArg (inverseAnswer o)
  apply congrArg packBuffer
  funext k
  apply virtualMemory s lay td ps pos par post fix
  have bound:=k.isLt
  unfold Rw TDw;omega
end CommitGolfCandidate.F64
