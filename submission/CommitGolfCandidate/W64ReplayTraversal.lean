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
  stride : s.getReg .x30=2048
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
structure Start (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (setupPC c r)
  src : s.getReg (sourceReg r)=wordAddress (sourceAt r g)

theorem begin_level (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start c r g s) :
    Entry c r g 0 (seq s (setupOps r)) := by
  have h:=setup_targets r s g small st.groupReg st.bases
  have cm:=st.toCommon.congr (setup_keeps r s)
  by_cases z : r.val=0
  · have value:=setup_source_zero r s z
    exact ⟨setup_end c r s st.pc,value.trans (by simpa only [sourceReg,sourceAt,if_pos z] using st.src),
       h,cm.mode,cm.size,cm.kind,cm.stride⟩
  · have x:=setup_source r s (by omega)
    have sx : s.getReg .x12=wordAddress (source r g 0+4*(2*width r-1)) := by
      simpa only [sourceReg,sourceAt,if_neg z] using st.src
    rw [sx] at x
    refine ⟨setup_end c r s st.pc,x.trans ?_,h,cm.mode,cm.size,cm.kind,cm.stride⟩
    have hb : back r=32*(2*width r-1) := by fin_cases r <;> simp_all [back,width]
    rw [hb];exact step_back _ _ (by fin_cases r <;> simp [width])

def level (r : Fin 5) (g : Nat) (s : MachineState) := roll r g (width r) 0 (seq s (setupOps r))
noncomputable def fixedLevel (o : Oracle) (r : Fin 5) (g : Nat) (s : MachineState) :=
  evaluated o r g (width r) 0 (seq s (setupOps r))
def levelSteps (r : Fin 5) := (setupOps r).length+steps r (width r) 0

theorem run_level (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start c r g s) :
    Runs image s (level r g s) (levelSteps r) (width r) := by
  have a:=setup_run c r s st.pc
  have b:=roll_run c r g (width r) 0 _ small (by omega) (Cursor.start (begin_level c r g s small st))
  have h:=compose (next:=roll r g (width r) 0) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact b)
  simpa only [level,levelSteps,pure_bind,Nat.zero_add] using h

theorem counted_level (o : Oracle) (r : Fin 5) (g : Nat) (s : MachineState) :
    o.run (level r g s)=pure (fixedLevel o r g s,width r) := roll_counted ..

theorem post_level (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start c r g s) (hit : t∈support (level r g s)) :
    t.pc=wordPC (finish c r) ∧ t.getReg .x12=wordAddress (target r g (width r-1)) ∧
    ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨end_,held⟩:=roll_post c r g (width r) 0 _ t (by omega) (Cursor.start (begin_level c r g s small st)) hit
  refine ⟨by simpa [here] using end_.pc,by simpa using end_.last (by omega),?_⟩
  intro q h
  exact (held q (by intro e;subst q;exact h (by decide)) (by intro e;subst q;exact h (by decide))).trans
    (setup_keeps r s q h)

/-- The index cursor across a level: no stage moves it (copy 3's latch does). -/
theorem level_index (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start c r g s) (hit : t∈support (level r g s)) :
    t.getReg .x21=s.getReg .x21 := by
  have ⟨_,held⟩:=roll_post c r g (width r) 0 _ t (by omega) (Cursor.start (begin_level c r g s small st)) hit
  exact (held _ (by decide) (by decide)).trans (setup_index r s)

theorem frame_roll (origin s t : MachineState) (c : Fin OpeningCode.K) (r : Fin 5) (g k j : Nat) (small : g<65536)
    (room : j+k≤ width r) (cur : Cursor c r g j s) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (roll r g k j s)) : ∃ h, MemoryAt origin t h := by
  induction k generalizing s j heap with
  | zero => simp only [roll,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ k ih =>
    rw [roll,mem_support_bind_iff] at hit;obtain ⟨u,one,tail⟩:=hit
    obtain ⟨y,rfl⟩:=witness r g j s u one
    exact ih _ (j+1) (by omega) (cursor_after cur (by omega) y) _
      (store origin s heap c r g j y small (by omega) (cur.live (by omega)) m) tail

theorem frame_level (origin s t : MachineState) (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat) (small : g<65536)
    (st : Start c r g s) (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (level r g s)) :
    ∃ h, MemoryAt origin t h :=
  frame_roll origin _ t c r g _ 0 small (by omega) (Cursor.start (begin_level c r g s small st)) heap
    (m.congr (setup_mem r s)) hit

theorem content_level {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (c : Fin OpeningCode.K) (r : Fin 5) (g : Nat)
    (small : g<65536) (st : Start c r g s) (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedLevel o r g s) (Replay.row (65536+g) (width r) (fromOracle o td r heap) heap) := by
  have empty (b : Nat) (f h : Heap) : partialRow b 0 f h=h := by
    funext n;unfold partialRow;exact if_neg (by omega)
  have h:=roll_memory o td origin _ heap c r g (width r) 0 small (by omega) (Cursor.start (begin_level c r g s small st))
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
def siteAt (c : Fin OpeningCode.K) (left : Nat) := if left=0 then OpeningCode.A0+223+223*c.val else setupPC c (stageAt left)
structure StageEntry (c : Fin OpeningCode.K) (g left : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (siteAt c left)
  src : 0< left → s.getReg (sourceReg (stageAt left))=wordAddress (sourceAt (stageAt left) g)

private theorem startOf {c g i s} (st : StageEntry c g (i+1) s) : Start c (stageAt (i+1)) g s :=
  ⟨st.toCommon,by simpa only [siteAt,Nat.succ_ne_zero,ite_false] using st.pc,st.src (by omega)⟩

private theorem links : ∀ c : Fin OpeningCode.K, ∀ i : Fin 5, finish c (stageAt (i.val+1))=siteAt c i.val ∧
    (0< i.val → sourceReg (stageAt i.val)=.x12) := by decide +kernel

private theorem links_address (i : Fin 5) (g : Nat) (pos : 0< i.val) :
    target (stageAt (i.val+1)) g (width (stageAt (i.val+1))-1)=sourceAt (stageAt i.val) g := by
  fin_cases i <;> simp [stageAt,sourceAt,source,target,node,width,treeWord] at pos ⊢ <;> omega

private theorem not_last : ∀ i : Fin 5, 0< i.val → (stageAt (i.val+1)).val≠4 := by decide

private theorem nextStage {c g i s t} (small : g<65536) (hi : i<5) (st : StageEntry c g (i+1) s)
    (hit : t∈support (level (stageAt (i+1)) g s)) :
    StageEntry c g i t ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨pc,addr,kept⟩:=post_level _ _ _ _ _ small (startOf st) hit
  let d : Fin 5:=⟨i,hi⟩
  refine ⟨⟨st.toCommon.congr kept,pc.trans (congrArg wordPC (links c d).1),?_⟩,kept⟩
  intro pos
  rw [(links c d).2 pos,←links_address d g pos];exact addr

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
theorem group_cost : groupSteps 5=219 ∧ groupCalls 5=62 := by decide +kernel

theorem run_stages (c : Fin OpeningCode.K) (g i : Nat) (s : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry c g i s) :
    Runs image s (stages g i s) (groupSteps i) (groupCalls i) := by
  induction i generalizing s with
  | zero => simp [Runs,stages,groupSteps,groupCalls,Execution.charge]
  | succ i ih =>
    apply compose (run_level _ _ _ _ small (startOf st))
    intro t h;exact ih t (by omega) (nextStage small (by omega) st h).1

theorem post_stages (c : Fin OpeningCode.K) (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry c g i s)
    (hit : t∈support (stages g i s)) :
    t.pc=wordPC (OpeningCode.A0+223+223*c.val) ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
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

/-- The index cursor across the stages: unchanged. -/
theorem stages_index (c : Fin OpeningCode.K) (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry c g i s)
    (hit : t∈support (stages g i s)) : t.getReg .x21=s.getReg .x21 := by
  induction i generalizing s with
  | zero =>
    simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t;rfl
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    have here_:=level_index _ _ _ _ _ small (startOf st) h
    have rest:=ih u (by omega) (nextStage small (by omega) st h).1 more
    rw [rest,here_]

theorem counted_stages (o : Oracle) (g i : Nat) (s : MachineState) :
    o.run (stages g i s)=pure (fixedStages o g i s,groupCalls i) := by
  induction i generalizing s with
  | zero => exact oracle_run_pure ..
  | succ i ih => rw [stages,oracle_run_bind,counted_level,pure_bind];dsimp only;rw [ih,pure_bind] <;> rfl

theorem arbitrary_stages (origin s t : MachineState) (c : Fin OpeningCode.K) (g i : Nat) (small : g<65536) (hi : i≤5) (st : StageEntry c g i s)
    (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (stages g i s)) : ∃ h, MemoryAt origin t h := by
  induction i generalizing s heap with
  | zero => simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    obtain ⟨data_,state⟩:=frame_level origin s u _ _ g small (startOf st) heap m h
    exact ih _ (by omega) (nextStage small (by omega) st h).1 data_ state more

def updated {w : Nat} (o : Oracle) (td : BitVec w) (g : Nat) : Nat → Heap → Heap
  | 0,heap => heap
  | i+1,heap => updated o td g i (Replay.row (65536+g) (width (stageAt (i+1)))
      (fromOracle o td (stageAt (i+1)) heap) heap)
theorem update_group {w : Nat} (o : Oracle) (td : BitVec w) (g : Nat) (heap : Heap) :
    updated o td g 5 heap=Replay.group (fun n => o.compression (serializedPair td (n-2097152)))
      (Replay.parent o) (65536+g) heap := rfl

theorem fixed_stages_memory {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (c : Fin OpeningCode.K) (g i : Nat)
    (small : g<65536) (hi : i≤5) (st : StageEntry c g i s) (heap : Heap)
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
    exact ih t (by omega) (nextStage small (by omega) st hit).1 _ (content_level o td origin s c r g small (startOf st) heap m pairs)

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
  indexPtr : s.getReg .x21+BitVec.ofNat 64 (8*(copyOf left).val)=indexAt j
  endPtr : s.getReg .x31=indexAt (j+left)
  pairBase : s.getReg .x28=4831842472
  stride : s.getReg .x30=2048
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)

def groupId (i : Index) := i.val/256
theorem group_bound (i : Index) : groupId i<65536 := by have := i.isLt;unfold groupId;change i.val<16777216 at this;omega

theorem copy_next (left : Nat) (h : (copyOf (left+1)).val<127) : 0<left ∧ (copyOf left).val=(copyOf (left+1)).val+1 := by
  simp only [copyOf] at h ⊢;omega
theorem copy_last (left : Nat) (h : (copyOf (left+1)).val=127) : (left+1)%128=1 ∧ (copyOf left).val=0 := by
  simp only [copyOf] at h ⊢;omega

private theorem cursor_step (x : Word) (j c : Nat) (h : x+BitVec.ofNat 64 (8*c)=indexAt j) :
    x+BitVec.ofNat 64 (8*(c+1))=indexAt (j+1) := by
  unfold indexAt at *
  rw [show 8*(c+1)=8*c+8 by omega,BitVec.ofNat_add,←BitVec.add_assoc,h,←BitVec.ofNat_add]
  apply congrArg;omega

private theorem site_five : ∀ c : Fin OpeningCode.K, copyPC c+4=siteAt c 5 := by decide +kernel

private theorem loop_copy (left : Nat) : loopPC (left+1)=wordPC (copyPC (copyOf (left+1))) := by
  simp only [loopPC,Nat.succ_ne_zero,ite_false]

private theorem at_group (i : Index) (s : MachineState) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    StageEntry (copyOf (left+1)) (groupId i) 5 (indexed (copyOf (left+1)) s) := by
  let c:=copyOf (left+1)
  have ⟨q,a⟩:=index_regs c s i (by rw [st.indexPtr];exact v) st.pairBase
  have p : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  exact ⟨⟨q,(index_keep c s _ (by decide) (by decide)).trans st.mode,(index_keep c s _ (by decide) (by decide)).trans st.size,
    (index_keep c s _ (by decide) (by decide)).trans st.kind,(index_keep c s _ (by decide) (by decide)).trans st.stride,
    fun i => (index_keep c s _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (st.bases i)⟩,
    (index_pc c s p).trans (congrArg wordPC (site_five c)),fun _ => by simpa [sourceReg,sourceAt,stageAt,groupId] using a⟩

/-- Copy `K-1` of the unrolled body ends with the latch (cursor bump, exit test, loop jump); the others fall through. -/
def finishCopy (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) := if c.val=127 then latched t left else t

def one (i : Index) (left : Nat) (s : MachineState) : Trace := do
  let t ← stages (groupId i) 5 (indexed (copyOf left) s)
  return finishCopy (copyOf left) t left

noncomputable def fixedOne (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :=
  finishCopy (copyOf left) (fixedStages o (groupId i) 5 (indexed (copyOf left) s)) left

def stepCost (left : Nat) := if left%128=1 then 223+latchSteps left else 223

private theorem runs_done (t : MachineState) : Runs image t (pure t) 0 0 := by simp [Runs,Execution.charge]

theorem one_counted (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :
    o.run (one i left s)=pure (fixedOne o i left s,62) := by
  rw [one,oracle_run_bind,counted_stages,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,group_cost.2,fixedOne]

theorem finish_mem (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) : (finishCopy c t left).mem=t.mem := by
  unfold finishCopy;split <;> rfl

theorem one_run (i : Index) (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    Runs image s (one i (left+1) s) (stepCost (left+1)) 62 := by
  let c:=copyOf (left+1)
  have pc : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have valid : accessValid (s.getReg .x21+BitVec.ofNat 64 (8*c.val)) 8=true := by
    rw [st.indexPtr];unfold GroupedOpening.indexAt
    apply Opening.aligned_access
    · omega
    · change 9395245088+8*j+8≤68719476736;omega
  have a:=index_run c s pc valid
  have ent:=at_group i s j left st v
  have b:=run_stages c (groupId i) 5 (indexed c s) (group_bound i) (by decide) ent
  by_cases three : c.val=127
  · have cl:=copy_last left three
    have cc:= compose (next:=fun t => Pure.pure (finishCopy c t (left+1))) b (by
      intro t hit
      have ⟨last,reg⟩:=post_stages c _ 5 _ t (group_bound i) (by decide) ent hit
      have moved:=stages_index c _ 5 _ t (group_bound i) (by decide) ent hit
      have last' : t.pc=wordPC 41037 := by rw [last,three]
      have idx : (bumped t).getReg .x21=GroupedOpening.indexAt (j+1) := by
        change t.getReg .x21+signExtend12 (1024 : BitVec 12)=_
        rw [moved,index_keep _ _ .x21 (by decide) (by decide)]
        have h:=cursor_step _ j 127 (by simpa only [c,three] using st.indexPtr)
        rw [show signExtend12 (1024 : BitVec 12)=BitVec.ofNat 64 (8*(127+1)) from rfl];exact h
      have r:=latch_run t j (left+1) last' idx ((reg .x31 (by decide)).trans ((index_keep _ _ _ (by decide) (by decide)).trans st.endPtr))
        (by omega) bound cl.1
      simpa only [finishCopy,three,ite_true] using r)
    have d:=compose (next:=fun _ => one i (left+1) s) a (by
      intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact cc)
    have e : stepCost (left+1)=4+(219+latchSteps (left+1)) := by
      unfold stepCost;rw [if_pos (copy_last left three).1];omega
    rw [e];simpa only [one,pure_bind,group_cost.1,group_cost.2,Nat.zero_add,Nat.add_zero] using d
  · have cc:= compose (next:=fun t => Pure.pure (finishCopy c t (left+1))) b (by
      intro t _
      simp only [finishCopy,three,ite_false]
      exact runs_done t)
    have d:=compose (next:=fun _ => one i (left+1) s) a (by
      intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact cc)
    have e : stepCost (left+1)=4+219 := by
      unfold stepCost;apply if_neg;intro h;apply three;show (copyOf (left+1)).val=127;simp only [copyOf];omega
    rw [e];simpa only [one,pure_bind,group_cost.1,group_cost.2,Nat.zero_add,Nat.add_zero] using d

def positionWrites : List Reg := [.x7,.x10,.x12,.x20,.x21,.x29]
theorem one_post (i : Index) (s t : MachineState) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (hit : t∈support (one i (left+1) s)) :
    LoopAt (j+1) left t ∧ ∀ q, q∉positionWrites → t.getReg q=s.getReg q := by
  let c:=copyOf (left+1)
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  have ent:=at_group i s j left st v
  have ⟨last,reg⟩:=post_stages c _ 5 _ u (group_bound i) (by decide) ent seen
  have moved:=stages_index c _ 5 _ u (group_bound i) (by decide) ent seen
  have kept (q : Reg) (q7 : Reg.x7≠q) (q10 : Reg.x10≠q) (qm : q∉modified) :
      u.getReg q=s.getReg q := (reg q qm).trans (index_keep _ _ q q7 q10)
  have u21 : u.getReg .x21=s.getReg .x21 := moved.trans (index_keep _ _ _ (by decide) (by decide))
  have keepEnd (q : Reg) (ok : q∉positionWrites) : (finishCopy c u (left+1)).getReg q=s.getReg q := by
    have flags : ∀ x : Reg, x∉positionWrites →
        Reg.x21≠x ∧ Reg.x20≠x ∧ Reg.x7≠x ∧ Reg.x10≠x ∧ x∉modified := by intro x;cases x <;> decide +kernel
    obtain ⟨a,b,c',d,e⟩:=flags q ok
    have base : (finishCopy c u (left+1)).getReg q=u.getReg q := by
      unfold finishCopy;split
      · exact latch_reg u _ q (Ne.symm a)
      · rfl
    exact base.trans (kept q c' d e)
  have pcEnd : (finishCopy c u (left+1)).pc=loopPC left := by
    unfold finishCopy;split
    · rfl
    · rename_i three
      have cn:=copy_next left (by have := (copyOf (left+1)).isLt;simp only [OpeningCode.K] at this;omega)
      rw [last];simp only [loopPC,Nat.ne_of_gt cn.1,ite_false,copyPC,cn.2];apply congrArg;have := cn.2;omega
  have idxEnd : (finishCopy c u (left+1)).getReg .x21+BitVec.ofNat 64 (8*(copyOf left).val)=indexAt (j+1) := by
    unfold finishCopy;split
    · rename_i three
      have cl:=copy_last left three
      rw [latch_index,u21,cl.2]
      have h:=cursor_step _ j 127 (by simpa only [c,three] using st.indexPtr)
      rw [show (BitVec.ofNat 64 (8*0) : Word)=0#64 from rfl,BitVec.add_zero,
        show (1024 : Word)=BitVec.ofNat 64 (8*(127+1)) from rfl];exact h
    · rename_i three
      have cn:=copy_next left (by have := (copyOf (left+1)).isLt;simp only [OpeningCode.K] at this;omega)
      rw [u21,cn.2];exact cursor_step _ j _ st.indexPtr
  refine ⟨⟨pcEnd,idxEnd,?_,(keepEnd _ (by decide)).trans st.pairBase,(keepEnd _ (by decide)).trans st.stride,
    (keepEnd _ (by decide)).trans st.mode,(keepEnd _ (by decide)).trans st.size,(keepEnd _ (by decide)).trans st.kind,
    fun i => (keepEnd _ (by fin_cases i <;> decide)).trans (st.bases i)⟩,keepEnd⟩
  rw [keepEnd _ (by decide),st.endPtr,show j+(left+1)=j+1+left by omega]

theorem one_frame (origin s t : MachineState) (i : Index) (j left : Nat) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (one i (left+1) s)) : ∃ h, MemoryAt origin t h := by
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  obtain ⟨h,vh⟩:=arbitrary_stages origin _ u _ _ 5 (group_bound i) (by decide) (at_group i s j left st v) heap
    (m.congr (index_mem _ s)) seen
  exact ⟨h,vh.congr (finish_mem ..)⟩

theorem fixed_one {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (i : Index) (j left : Nat)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedOne o i (left+1) s) (Replay.group (fun n => o.compression (serializedPair td (n-2097152)))
      (Replay.parent o) (Replay.groupOf i) heap) :=
  (fixed_stages_memory o td origin _ _ (groupId i) 5 (group_bound i) (by decide)
    (at_group i s j left st v) heap (m.congr (index_mem _ s)) pairs).congr (finish_mem ..)

end CommitGolfCandidate.W64.ReplayStep
