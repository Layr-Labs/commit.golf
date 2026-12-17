import CommitGolfCandidate.W64ReplayCore
import CommitGolfCandidate.W64ReplayMachine
import CommitGolfCandidate.W64ReplayMeaning
import CommitGolfCandidate.Layout2Records

set_option pp.maxSteps 180

-- W64ReplayLevel
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] execute ArtifactEncoding.decode readBuffer writeBits

def modified : List Reg := [.x10,.x12,.x21,.x29]
theorem setup_keeps (r : Fin 5) (s : MachineState) (q : Reg) (keep_ : q∉modified) :
    (seq s (setupOps r)).getReg q=s.getReg q := by
  have bounded : ∀ i : Fin 5, ∀ q : Reg, q∉modified → ∀ c∈setupOps i, dest c≠some q := by
    intro i q;cases q <;> fin_cases i <;> decide +kernel
  exact keep s _ q (bounded r q keep_)

structure Common (g : Nat) (s : MachineState) : Prop where
  groupReg : s.getReg .x7=BitVec.ofNat 64 (256*g)
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  stride : s.getReg .x19=2048
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)

theorem Common.congr {g s t} (c : Common g s) (h : ∀ q, q∉modified → t.getReg q=s.getReg q) : Common g t :=
  ⟨(h _ (by decide)).trans c.groupReg,(h _ (by decide)).trans c.mode,(h _ (by decide)).trans c.size,
    (h _ (by decide)).trans c.kind,(h _ (by decide)).trans c.stride,fun i => (h _ (by fin_cases i <;> decide)).trans (c.bases i)⟩

theorem step_back (S k : Nat) (hk : k≤ 63) :
    wordAddress (S+4*k)+BitVec.ofNat 64 (18446744073709551616-32*k)=wordAddress S := by
  unfold wordAddress;rw [←BitVec.ofNat_add];apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_ofNat]
  have e : 8*(S+4*k)+(18446744073709551616-32*k)=8*S+18446744073709551616 := by omega
  rw [e,Nat.add_mod_right]

def sourceReg (r : Fin 5) := if r.val=0 then Reg.x10 else Reg.x12
/-- What the source register holds at a stage's setup: stage 0's `a0` is its source; a later stage's `a2` is the
previous stage's last output, `4*(2*width r-1)` words past this stage's source. -/
def sourceAt (r : Fin 5) (g : Nat) := if r.val=0 then source r g 0 else source r g 0+4*(2*width r-1)
structure Start (r : Fin 5) (g : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (setupPC r)
  src : s.getReg (sourceReg r)=wordAddress (sourceAt r g)

theorem begin_level (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start r g s) :
    Entry r g 0 (seq s (setupOps r)) := by
  have h:=setup_targets r s g small st.groupReg st.bases
  have c:=st.toCommon.congr (setup_keeps r s)
  by_cases z : r.val=0
  · have value:=setup_source_zero r s z
    exact ⟨setup_end r s st.pc,value.trans (by simpa only [sourceReg,sourceAt,if_pos z] using st.src),
       h,c.mode,c.size,c.kind,c.stride⟩
  · have x:=setup_source r s (by omega)
    have sx : s.getReg .x12=wordAddress (source r g 0+4*(2*width r-1)) := by
      simpa only [sourceReg,sourceAt,if_neg z] using st.src
    rw [sx] at x
    refine ⟨setup_end r s st.pc,x.trans ?_,h,c.mode,c.size,c.kind,c.stride⟩
    have hb : back r=32*(2*width r-1) := by fin_cases r <;> simp_all [back,width]
    rw [hb];exact step_back _ _ (by fin_cases r <;> simp [width])

def level (r : Fin 5) (g : Nat) (s : MachineState) := roll r g (width r) 0 (seq s (setupOps r))
noncomputable def fixedLevel (o : Oracle) (r : Fin 5) (g : Nat) (s : MachineState) :=
  evaluated o r g (width r) 0 (seq s (setupOps r))
def levelSteps (r : Fin 5) := (setupOps r).length+steps r (width r) 0

theorem run_level (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start r g s) :
    Runs image s (level r g s) (levelSteps r) (width r) := by
  have a:=setup_run r s st.pc
  have b:=roll_run r g (width r) 0 _ small (by omega) (Cursor.start (begin_level r g s small st))
  have h:=compose (next:=roll r g (width r) 0) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact b)
  simpa only [level,levelSteps,pure_bind,Nat.zero_add] using h

theorem counted_level (o : Oracle) (r : Fin 5) (g : Nat) (s : MachineState) :
    o.run (level r g s)=pure (fixedLevel o r g s,width r) := roll_counted ..

theorem post_level (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start r g s) (hit : t∈support (level r g s)) :
    t.pc=wordPC (finish r) ∧ t.getReg .x12=wordAddress (target r g (width r-1)) ∧
    ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨end_,held⟩:=roll_post r g (width r) 0 _ t (by omega) (Cursor.start (begin_level r g s small st)) hit
  refine ⟨by simpa [here] using end_.pc,by simpa using end_.last (by omega),?_⟩
  intro q h
  exact (held q (by intro e;subst q;exact h (by decide)) (by intro e;subst q;exact h (by decide))).trans
    (setup_keeps r s q h)

/-- The index cursor across a level: only the last stage's setup moves it. -/
theorem level_index (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start r g s) (hit : t∈support (level r g s)) :
    t.getReg .x21=s.getReg .x21+(if r.val=4 then 8 else 0) := by
  have ⟨_,held⟩:=roll_post r g (width r) 0 _ t (by omega) (Cursor.start (begin_level r g s small st)) hit
  exact (held _ (by decide) (by decide)).trans (setup_index r s)

theorem frame_roll (origin s t : MachineState) (r : Fin 5) (g k j : Nat) (small : g<65536)
    (room : j+k≤ width r) (cur : Cursor r g j s) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (roll r g k j s)) : ∃ h, MemoryAt origin t h := by
  induction k generalizing s j heap with
  | zero => simp only [roll,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ k ih =>
    rw [roll,mem_support_bind_iff] at hit;obtain ⟨u,one,tail⟩:=hit
    obtain ⟨y,rfl⟩:=witness r g j s u one
    exact ih _ (j+1) (by omega) (cursor_after cur (by omega) y) _
      (store origin s heap r g j y small (by omega) (cur.live (by omega)) m) tail

theorem frame_level (origin s t : MachineState) (r : Fin 5) (g : Nat) (small : g<65536)
    (st : Start r g s) (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (level r g s)) :
    ∃ h, MemoryAt origin t h :=
  frame_roll origin _ t r g _ 0 small (by omega) (Cursor.start (begin_level r g s small st)) heap
    (m.congr (setup_mem r s)) hit

theorem content_level {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (r : Fin 5) (g : Nat)
    (small : g<65536) (st : Start r g s) (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedLevel o r g s) (Replay.row (65536+g) (width r) (fromOracle o td r heap) heap) := by
  have empty (b : Nat) (f h : Heap) : partialRow b 0 f h=h := by
    funext n;unfold partialRow;exact if_neg (by omega)
  have h:=roll_memory o td origin _ heap r g (width r) 0 small (by omega) (Cursor.start (begin_level r g s small st))
    (by rw [empty];exact m.congr (setup_mem r s)) pairs
  simpa only [fixedLevel,Nat.zero_add,complete_prefix] using h

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayGroups
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open Seg ReplayRow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def stageAt (left : Nat) : Fin 5 := ⟨(5-left)%5,Nat.mod_lt _ (by decide)⟩
def siteAt (left : Nat) := if left=0 then 12578 else setupPC (stageAt left)
structure StageEntry (g left : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (siteAt left)
  src : 0< left → s.getReg (sourceReg (stageAt left))=wordAddress (sourceAt (stageAt left) g)

private theorem startOf {g i s} (st : StageEntry g (i+1) s) : Start (stageAt (i+1)) g s :=
  ⟨st.toCommon,by simpa only [siteAt,Nat.succ_ne_zero,ite_false] using st.pc,st.src (by omega)⟩

private theorem links : ∀ i : Fin 5, finish (stageAt (i.val+1))=siteAt i.val ∧
    (0< i.val → sourceReg (stageAt i.val)=.x12) := by decide +kernel

private theorem links_address (i : Fin 5) (g : Nat) (pos : 0< i.val) :
    target (stageAt (i.val+1)) g (width (stageAt (i.val+1))-1)=sourceAt (stageAt i.val) g := by
  fin_cases i <;> simp [stageAt,sourceAt,source,target,node,width,treeWord] at pos ⊢ <;> omega

private theorem not_last : ∀ i : Fin 5, 0< i.val → (stageAt (i.val+1)).val≠4 := by decide

private theorem nextStage {g i s t} (small : g<65536) (hi : i<5) (st : StageEntry g (i+1) s)
    (hit : t∈support (level (stageAt (i+1)) g s)) :
    StageEntry g i t ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨pc,addr,kept⟩:=post_level _ _ _ _ small (startOf st) hit
  let d : Fin 5:=⟨i,hi⟩
  refine ⟨⟨st.toCommon.congr kept,pc.trans (congrArg wordPC (links d).1),?_⟩,kept⟩
  intro pos
  rw [(links d).2 pos,←links_address d g pos];exact addr

def stages (g : Nat) : Nat → MachineState → Trace
  | 0,s => pure s
  | i+1,s => level (stageAt (i+1)) g s >>= stages g i
noncomputable def fixedStages (o : Oracle) (g : Nat) : Nat → MachineState → MachineState
  | 0,s => s
  | i+1,s => fixedStages o g i (fixedLevel o (stageAt (i+1)) g s)
def groupSteps : Nat → Nat
  | 0 => 0 | i+1 => levelSteps (stageAt (i+1))+groupSteps i
def groupCalls : Nat → Nat
  | 0 => 0 | i+1 => width (stageAt (i+1))+groupCalls i
theorem group_cost : groupSteps 5=220 ∧ groupCalls 5=62 := by decide +kernel

theorem run_stages (g i : Nat) (s : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry g i s) :
    Runs image s (stages g i s) (groupSteps i) (groupCalls i) := by
  induction i generalizing s with
  | zero => simp [Runs,stages,groupSteps,groupCalls,Execution.charge]
  | succ i ih =>
    apply compose (run_level _ _ _ small (startOf st))
    intro t h;exact ih t (by omega) (nextStage small (by omega) st h).1

theorem post_stages (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry g i s)
    (hit : t∈support (stages g i s)) :
    t.pc=wordPC 12578 ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
  induction i generalizing s with
  | zero =>
    simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t
    exact ⟨st.pc,fun _ _ => rfl⟩
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    have ⟨c,regs⟩:=nextStage small (by omega) st h
    have ⟨pc,kept⟩:=ih u (by omega) c more
    exact ⟨pc,fun q ok => (kept q ok).trans (regs q ok)⟩

private theorem last_stage : ∀ i : Fin 5, (stageAt (i.val+1)).val=4 ↔ i.val=0 := by decide

/-- The index cursor across the stages: one entry, in the last stage. -/
theorem stages_index (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry g i s)
    (hit : t∈support (stages g i s)) : t.getReg .x21=s.getReg .x21+(if i=0 then 0 else 8) := by
  induction i generalizing s with
  | zero =>
    simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t
    exact (BitVec.add_zero _).symm
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    have here_:=level_index _ _ _ _ small (startOf st) h
    have rest:=ih u (by omega) (nextStage small (by omega) st h).1 more
    have last:=last_stage ⟨i,by omega⟩
    rw [rest,here_]
    by_cases z : i=0
    · subst z
      simp only [show (stageAt (0+1)).val=4 from last.mpr rfl,if_pos,ite_true,Nat.add_one_ne_zero,ite_false]
      exact BitVec.add_zero _
    · have nl : (stageAt (i+1)).val≠4 := fun e => z (last.mp e)
      simp only [nl,z,ite_false,Nat.add_one_ne_zero]
      exact congrArg (· + (8 : Word)) (BitVec.add_zero _)

theorem counted_stages (o : Oracle) (g i : Nat) (s : MachineState) :
    o.run (stages g i s)=pure (fixedStages o g i s,groupCalls i) := by
  induction i generalizing s with
  | zero => exact oracle_run_pure ..
  | succ i ih => rw [stages,oracle_run_bind,counted_level,pure_bind];dsimp only;rw [ih,pure_bind] <;> rfl

theorem arbitrary_stages (origin s t : MachineState) (g i : Nat) (small : g<65536) (hi : i≤5) (st : StageEntry g i s)
    (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (stages g i s)) : ∃ h, MemoryAt origin t h := by
  induction i generalizing s heap with
  | zero => simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    obtain ⟨data_,state⟩:=frame_level origin s u _ g small (startOf st) heap m h
    exact ih _ (by omega) (nextStage small (by omega) st h).1 data_ state more

def updated {w : Nat} (o : Oracle) (td : BitVec w) (g : Nat) : Nat → Heap → Heap
  | 0,heap => heap
  | i+1,heap => updated o td g i (Replay.row (65536+g) (width (stageAt (i+1)))
      (fromOracle o td (stageAt (i+1)) heap) heap)
theorem update_group {w : Nat} (o : Oracle) (td : BitVec w) (g : Nat) (heap : Heap) :
    updated o td g 5 heap=Replay.group (fun n => o.compression (serializedPair td (n-2097152)))
      (Replay.parent o) (65536+g) heap := rfl

theorem fixed_stages_memory {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (g i : Nat)
    (small : g<65536) (hi : i≤5) (st : StageEntry g i s) (heap : Heap)
    (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedStages o g i s) (updated o td g i heap) := by
  induction i generalizing s heap with
  | zero => exact m
  | succ i ih =>
    let r:=stageAt (i+1)
    let t:=fixedLevel o r g s
    have hit : t∈support (level r g s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (t,width r)
      change (_,_)∈support (o.run (level r g s));rw [counted_level];simp [t]
    exact ih t (by omega) (nextStage small (by omega) st hit).1 _ (content_level o td origin s r g small (startOf st) heap m pairs)

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayPosition
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open TwoPermutationPrototype.GroupedOpening (indexAt)
open Seg
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

structure LoopAt (j left : Nat) (s : MachineState) : Prop where
  pc : s.pc=loopPC left
  indexPtr : s.getReg .x21=indexAt j
  endPtr : s.getReg .x31=indexAt (j+left)
  pairBase : s.getReg .x28=4831842472
  maskReg : s.getReg .x30=16776960
  stride : s.getReg .x19=2048
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)

def groupId (i : Index) := i.val/256
theorem group_bound (i : Index) : groupId i<65536 := by have := i.isLt;unfold groupId;change i.val<16777216 at this;omega

private theorem at_group (i : Index) (s : MachineState) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) : StageEntry (groupId i) 5 (indexed s) := by
  have ⟨q,a⟩:=index_regs s i (st.indexPtr ▸ v) st.pairBase st.maskReg
  have p : s.pc=wordPC 12354 := by simpa only [loopPC,Nat.succ_ne_zero,ite_false] using st.pc
  exact ⟨⟨q,(index_keep s _ (by decide) (by decide)).trans st.mode,(index_keep s _ (by decide) (by decide)).trans st.size,
    (index_keep s _ (by decide) (by decide)).trans st.kind,(index_keep s _ (by decide) (by decide)).trans st.stride,
    fun i => (index_keep s _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (st.bases i)⟩,
    index_pc s p,fun _ => by simpa [sourceReg,sourceAt,stageAt,groupId] using a⟩

def one (i : Index) (left : Nat) (s : MachineState) : Trace := do
  let t ← stages (groupId i) 5 (indexed s)
  return latched t left

noncomputable def fixedOne (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :=
  latched (fixedStages o (groupId i) 5 (indexed s)) left

theorem one_counted (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :
    o.run (one i left s)=pure (fixedOne o i left s,62) := by
  rw [one,oracle_run_bind,counted_stages,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,group_cost.2,fixedOne]

theorem one_run (i : Index) (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    Runs image s (one i (left+1) s) 225 62 := by
  have pc:s.pc=wordPC 12354 := by simpa [loopPC] using st.pc
  have valid : accessValid (s.getReg .x21) 8=true := by
    rw [st.indexPtr];unfold GroupedOpening.indexAt
    apply Opening.aligned_access
    · omega
    · change 9395245088+8*j+8≤68719476736;omega
  have a:=index_run s pc valid
  have ent:=at_group i s j left st v
  have b:=run_stages (groupId i) 5 (indexed s) (group_bound i) (by decide) ent
  have c:= compose (next:=fun t => Pure.pure (latched t (left+1))) b (by
    intro t hit
    have ⟨last,reg⟩:=post_stages _ 5 _ t (group_bound i) (by decide) ent hit
    have moved:=stages_index _ 5 _ t (group_bound i) (by decide) ent hit
    have idx : t.getReg .x21=indexAt (j+1) := by
      rw [moved,if_neg (by decide),index_keep _ .x21 (by decide) (by decide),st.indexPtr]
      change BitVec.ofNat 64 (9395245088+8*j)+BitVec.ofNat 64 8=_
      rw [←BitVec.ofNat_add];apply congrArg;omega
    exact latch_run t j (left+1) last idx ((reg .x31 (by decide)).trans ((index_keep _ _ (by decide) (by decide)).trans st.endPtr)) (by omega) bound)
  have d:=compose (next:=fun _ => one i (left+1) s) a (by
    intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact c)
  simpa only [one,pure_bind,group_cost.1,group_cost.2,Nat.zero_add,Nat.add_zero] using d

def positionWrites : List Reg := [.x7,.x10,.x12,.x20,.x21,.x29]
theorem one_post (i : Index) (s t : MachineState) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (hit : t∈support (one i (left+1) s)) :
    LoopAt (j+1) left t ∧ ∀ q, q∉positionWrites → t.getReg q=s.getReg q := by
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  have ⟨_,reg⟩:=post_stages _ 5 _ u (group_bound i) (by decide) (at_group i s j left st v) seen
  have kept (q : Reg) (q7 : Reg.x7≠q) (q10 : Reg.x10≠q) (qm : q∉modified) :
      u.getReg q=s.getReg q := (reg q qm).trans (index_keep _ q q7 q10)
  have keepEnd (q : Reg) (ok : q∉positionWrites) : (latched u (left+1)).getReg q=s.getReg q := by
    have flags : ∀ x : Reg, x∉positionWrites →
        Reg.x21≠x ∧ Reg.x20≠x ∧ Reg.x7≠x ∧ Reg.x10≠x ∧ x∉modified := by intro x;cases x <;> decide +kernel
    obtain ⟨a,b,c,d,e⟩:=flags q ok
    exact (latch_reg u _ q).trans (kept q c d e)
  refine ⟨⟨rfl,?_,?_,(keepEnd _ (by decide)).trans st.pairBase,(keepEnd _ (by decide)).trans st.maskReg,(keepEnd _ (by decide)).trans st.stride,
    (keepEnd _ (by decide)).trans st.mode,(keepEnd _ (by decide)).trans st.size,(keepEnd _ (by decide)).trans st.kind,
    fun i => (keepEnd _ (by fin_cases i <;> decide)).trans (st.bases i)⟩,keepEnd⟩
  · have moved:=stages_index _ 5 _ u (group_bound i) (by decide) (at_group i s j left st v) seen
    rw [latch_index,moved,if_neg (by decide),index_keep _ .x21 (by decide) (by decide),st.indexPtr]
    change BitVec.ofNat 64 (9395245088+8*j)+BitVec.ofNat 64 8=_
    rw [←BitVec.ofNat_add];apply congrArg;omega
  · rw [keepEnd _ (by decide),st.endPtr,show j+(left+1)=j+1+left by omega]

theorem one_frame (origin s t : MachineState) (i : Index) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (one i (left+1) s)) : ∃ h, MemoryAt origin t h := by
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  obtain ⟨h,vh⟩:=arbitrary_stages origin _ u _ 5 (group_bound i) (by decide) (at_group i s j left st v) heap (m.congr (index_mem s)) seen
  exact ⟨h,vh.congr (latch_mem ..)⟩

theorem fixed_one {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (i : Index) (j left : Nat)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedOne o i (left+1) s) (Replay.group (fun n => o.compression (serializedPair td (n-2097152)))
      (Replay.parent o) (Replay.groupOf i) heap) :=
  (fixed_stages_memory o td origin _ (groupId i) 5 (group_bound i) (by decide)
    (at_group i s j left st v) heap (m.congr (index_mem s)) pairs).congr (latch_mem ..)

end CommitGolfCandidate.W64.ReplayStep
