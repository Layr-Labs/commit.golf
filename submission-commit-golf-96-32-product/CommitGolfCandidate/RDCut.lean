import CommitGolfCandidate.S5NodeFrame
import CommitGolfCandidate.RDCache
import CommitGolfCandidate.RungAUpper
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
  pristine : ∀ a n,7650410528≤a → a+n≤7650410624 → readBuffer s a n=0
def LowPhase := ∀ (o : Oracle) (m : Message) (r : Tape) (s : MachineState),AfterDraw m r s →
  ∃ v,MRun o s 226523642 v 773356047 78118915 ∧ v.pc=Late.pcAt (nextPC 6) ∧ Env v ∧ v.getReg .x28=4294918143 ∧
    v.getReg .x10=Z 5351936320 ∧ v.getReg .x12=Z 5360324896 ∧
    Ground o m r v ∧ Upper.Levels o.compression (leafAt o m r) 6 v ∧ (∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer v a n=0)
private theorem schedule : Upper.bill layerSteps 2=786619 ∧ Upper.bill layerCycles 2=1704130 ∧ Upper.bill nodes 2=131073 := by decide +kernel
theorem throughEight (law : LowPhase) (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (seed:AfterDraw m r s) :
    ∃ w,MRun o s 227310261 w 775060177 78249988 ∧ w.pc=S5Machine.pcAt 228095 ∧ Env w ∧
      (w.getReg .x10=5364519328 ∧ w.getReg .x12=5366616480) ∧ Ground o m r w ∧
      S5Machine.TreeState o.compression (leafAt o m r) w 8 w ∧ (∀ a n,5366616544≤a → a+n≤5905584160 → readBuffer w a n=0) := by
  obtain ⟨v,pre,ip,env,mask,x10v,x12v,g,lev,blank⟩:=law o m r s seed
  obtain ⟨w,upper,wp,envw,_,_,known,gaps,frame,_,_,carry8⟩:=Upper.suffixChain o (leafAt o m r) v env ip mask ⟨x10v,x12v⟩ lev g.gaps 2 le_rfl
  rw [schedule.1,schedule.2.1,schedule.2.2] at upper
  have ground : Ground o m r w := by
    refine ⟨?_,?_,?_,?_,gaps,?_⟩
    · intro i bi;obtain ⟨lo,hi⟩:=cache_fit i bi
      exact (frame _ _ (by omega) (Or.inr ((by decide : 5366616544≤Late.rowBase).trans lo))).trans (g.leaves i bi)
    · intro i;have b:=S5Machine.salt_limits i
      exact (frame _ _ (b.2.trans (by decide)) (Or.inr ((by decide : 5366616544≤S5Machine.rowBase).trans b.1))).trans (g.salts i)
    · intro j bj
      have e:=Late.nodeEnd 5 j (by decide) bj
      change Late.nodeAddress 5 j+32≤5351936320 at e
      exact (frame _ _ (by omega) (Or.inl e)).trans (g.fives j bj)
    · intro h bh i bi
      have e:=Late.nodeEnd h i (by omega) bi
      have m:=Late.levelOffset_mono (a:=h+1) (b:=6) (by omega)
      change Late.levelOffset (h+1)≤1056964896 at m
      change Late.nodeAddress h i+32≤4294971424+Late.levelOffset (h+1) at e
      exact (frame _ _ (by omega) (Or.inl (by omega))).trans (g.omitted h bh i bi)
    · intro a n lo hi
      exact (frame a n (by omega) (Or.inr (by omega))).trans (g.pristine a n lo hi)
  refine ⟨w,pre.trans upper,wp,envw,carry8 rfl,ground,⟨?_,fun _ _ _ _=>rfl,by decide,R5.gaps_at w gaps⟩,?_⟩
  rotate_left
  · intro a n lo hi;exact (frame _ _ (by omega) (Or.inr lo)).trans (blank _ _ (by omega) hi)
  intro k bound i hi
  split
  · rename_i lo;exact ground.omitted k lo i hi
  · rename_i lo
    by_cases k5:k=5
    · subst k5;exact (ground.fives i hi).trans (RungC.refNode o m r 5 i (by decide))
    · exact (known k (by omega) bound i hi).trans (R5.low_node _ _ _ _ bound)
end CommitGolfCandidate.RungD
