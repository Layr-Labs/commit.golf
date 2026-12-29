import CommitGolfCandidate.S5NodeFrame
import CommitGolfCandidate.RDCache
import CommitGolfCandidate.RungACache
import CommitGolfCandidate.R5Nodes
set_option Elab.async false
set_option maxRecDepth 9000
namespace CommitGolfCandidate.RungD
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open RungA
structure Ground (o : Oracle) (m : Message) (r : Tape) (s : MachineState) : Prop where
  leaves : ∀ i,i<LENGTH+2 → readBuffer s (cache i) 32=Late.node (tree o m r) 0 i
  salts : ∀ i : Index,readBuffer s (Late.sharedSaltAddr i.val) 24=R4.pairSalts r i
  fives : ∀ j,j<Late.levelCount 5 → readBuffer s (Late.nodeAddress 5 j) 32=Late.node (tree o m r) 5 j
  omitted : ∀ h,h<5 → ∀ i,i<Late.levelCount h → readBuffer s (Late.nodeAddress h i) 32=0
  gaps : Late.Gaps s
def LowPhase := ∀ (o : Oracle) (m : Message) (r : Tape) (s : MachineState),AfterDraw m r s →
  ∃ v,MRun o s 253828277 v 800660682 78118915 ∧ v.pc=Late.pcAt 230529 ∧ Env v ∧ v.getReg .x28=16383 ∧
    Ground o m r v ∧ Upper.Levels o.compression (fun k=>Chained.pad31 (leafAt o m r k)) 6 v ∧ (∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer v a n=0)
/-- The cache already supplies level six. Pass its padded rows directly to the tagged stream. -/
theorem throughSix (law : LowPhase) (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (seed:AfterDraw m r s) :
    ∃ w,MRun o s 253828277 w 800660682 78118915 ∧ w.pc=S5Machine.pcAt 230529 ∧ Ground o m r w ∧
      S5Machine.TreeState o.compression (fun k=>Chained.pad31 (leafAt o m r k)) w 6 w ∧ (∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer w a n=0) := by
  obtain ⟨w,pre,ip,_,_,ground,known,blank⟩:=law o m r s seed
  refine ⟨w,pre,ip,ground,⟨?_,fun _ _ _ _=>rfl,by decide,R5.gaps_at w ground.gaps⟩,blank⟩
  intro k bound i hi
  split
  · rename_i lo;exact ground.omitted k lo i hi
  · rename_i lo
    by_cases k5:k=5
    · subst k5;exact (ground.fives i hi).trans (RungC.refNode o m r 5 i (by decide))
    · exact (known k (by omega) bound i hi).trans (R5.low_node _ _ _ _ bound)
end CommitGolfCandidate.RungD
