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

def modified : List Reg := [.x10,.x12,.x17,.x29]
theorem setup_keeps (v : Fin 32) (r : Fin 5) (s : MachineState) (q : Reg) (keep_ : q∉modified) :
    (seq s (setupOps v r)).getReg q=s.getReg q := by
  have bounded : ∀ u : Fin 32, ∀ i : Fin 5, ∀ q : Reg, q∉modified → ∀ c∈setupOps u i, dest c≠some q := by
    intro u i q;cases q <;> fin_cases i <;> revert u <;> decide +kernel
  exact keep s _ q (bounded v r q keep_)

structure Common (g : Nat) (s : MachineState) : Prop where
  groupReg : s.getReg .x7=BitVec.ofNat 64 (256*g)
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  stride : s.getReg .x30=2048
  stride2 : s.getReg .x4=4096
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)
  basesPlus : ∀ i : Fin 5, s.getReg (basePlusReg i)=wordAddress (target i 0 1)

theorem Common.congr {g s t} (c : Common g s) (h : ∀ q, q∉modified → t.getReg q=s.getReg q) : Common g t :=
  ⟨(h _ (by decide)).trans c.groupReg,(h _ (by decide)).trans c.mode,(h _ (by decide)).trans c.size,
    (h _ (by decide)).trans c.kind,(h _ (by decide)).trans c.stride,(h _ (by decide)).trans c.stride2,
    fun i => (h _ (by fin_cases i <;> decide)).trans (c.bases i),
    fun i => (h _ (by fin_cases i <;> decide)).trans (c.basesPlus i)⟩

theorem step_back_gen (S b off : Nat) (hb : b ≤ 2048) (heq : 8 * (S + off) = 8 * S + b) :
    wordAddress (S + off) + BitVec.ofNat 64 (18446744073709551616 - b) = wordAddress S := by
  unfold wordAddress; rw [←BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have e : 8 * (S + off) + (18446744073709551616 - b) = 8 * S + 18446744073709551616 := by omega
  rw [e, Nat.add_mod_right]

def sourceReg (r : Fin 5) := if r.val=0 then Reg.x10 else Reg.x12
def prevEnd (v : Fin 32) (r : Fin 5) : Nat :=
  if h : 0 < r.val then endCell v ⟨r.val - 1, by omega⟩ else 0
def sourceAt (v : Fin 32) (r : Fin 5) (g : Nat) :=
  if r.val=0 then source r g (startCell v r) else source r g 0 + 4 * prevEnd v r

structure Start (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (setupPC v r)
  src : s.getReg (sourceReg r)=wordAddress (sourceAt v r g)

private theorem back_arith : ∀ v : Fin 32, ∀ r : Fin 5, 0 < r.val →
    back v r ≤ 992 ∧ 8 * (4 * prevEnd v r) = 8 * (8 * startCell v r) + back v r := by
  decide +kernel

theorem begin_level (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start v r g s) :
    Entry v r g 0 (seq s (setupOps v r)) := by
  have h:=setup_targets v r s g small st.groupReg st.bases st.basesPlus
  have cm:=st.toCommon.congr (setup_keeps v r s)
  rw [← ptrCell_zero v r] at h
  by_cases z : r.val=0
  · have value:=setup_source_zero v r s z
    have src0 : s.getReg .x10 = wordAddress (source r g (ptrCell v r 0)) := by
      rw [ptrCell_zero]; simpa only [sourceReg,sourceAt,if_pos z] using st.src
    exact ⟨setup_end v r s st.pc,value.trans src0,
       h,cm.mode,cm.size,cm.kind,cm.stride,cm.stride2⟩
  · have pos : 0 < r.val := by omega
    have x:=setup_source v r s pos
    have sx : s.getReg .x12=wordAddress (source r g 0+4*prevEnd v r) := by
      simpa only [sourceReg,sourceAt,if_neg z] using st.src
    rw [sx] at x
    refine ⟨setup_end v r s st.pc,x.trans ?_,h,cm.mode,cm.size,cm.kind,cm.stride,cm.stride2⟩
    rw [ptrCell_zero]
    have ba := back_arith v r pos
    have s_eq : source r g (startCell v r) = source r g 0 + 8 * startCell v r := by
      fin_cases r <;> simp [source,node,treeWord] at z ⊢ <;> omega
    have lhs_eq : source r g 0 + 4 * prevEnd v r = source r g (startCell v r) + (4 * prevEnd v r - 8 * startCell v r) := by
      rw [s_eq]; omega
    rw [lhs_eq]
    exact step_back_gen (source r g (startCell v r)) (back v r) (4 * prevEnd v r - 8 * startCell v r)
      (by omega) (by rw [s_eq]; omega)

def level (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) := roll v r g (width r) 0 (seq s (setupOps v r))
noncomputable def fixedLevel (o : Oracle) (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) :=
  evaluated o v r g (width r) 0 (seq s (setupOps v r))
def levelSteps (v : Fin 32) (r : Fin 5) := (setupOps v r).length+steps v r (width r) 0
def levelCalls (v : Fin 32) (r : Fin 5) := calls v r (width r) 0

theorem run_level (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) (small : g<65536) (st : Start v r g s) :
    Runs image s (level v r g s) (levelSteps v r) (levelCalls v r) := by
  have a:=setup_run v r s st.pc
  have b:=roll_run v r g (width r) 0 _ small (by omega) (Cursor.start (begin_level v r g s small st))
  have h:=compose (next:=roll v r g (width r) 0) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact b)
  simpa only [level,levelSteps,levelCalls,pure_bind,Nat.zero_add] using h

theorem counted_level (o : Oracle) (v : Fin 32) (r : Fin 5) (g : Nat) (s : MachineState) :
    o.run (level v r g s)=pure (fixedLevel o v r g s,levelCalls v r) := roll_counted ..

theorem post_level (v : Fin 32) (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start v r g s) (hit : t∈support (level v r g s)) :
    t.pc=wordPC (finish v r) ∧ t.getReg .x12=wordAddress (target r g (endCell v r)) ∧
    ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨end_,held⟩:=roll_post v r g (width r) 0 _ t (by omega) (Cursor.start (begin_level v r g s small st)) hit
  refine ⟨by simpa [here] using end_.pc,by simpa using end_.last (by omega),?_⟩
  intro q h
  exact (held q (by intro e;subst q;exact h (by decide)) (by intro e;subst q;exact h (by decide))).trans
    (setup_keeps v r s q h)

/-- The index cursor across a level: no stage moves it (copy K-1's latch does). -/
theorem level_index (v : Fin 32) (r : Fin 5) (g : Nat) (s t : MachineState) (small : g<65536) (st : Start v r g s) (hit : t∈support (level v r g s)) :
    t.getReg .x17=s.getReg .x17 := by
  have ⟨_,held⟩:=roll_post v r g (width r) 0 _ t (by omega) (Cursor.start (begin_level v r g s small st)) hit
  exact (held _ (by decide) (by decide)).trans (setup_index v r s)

theorem frame_roll (origin s t : MachineState) (v : Fin 32) (r : Fin 5) (g k j : Nat) (small : g<65536)
    (room : j+k≤ width r) (cur : Cursor v r g j s) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (roll v r g k j s)) : ∃ h, MemoryAt origin t h := by
  induction k generalizing s j heap with
  | zero => simp only [roll,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ k ih =>
    rw [roll,mem_support_bind_iff] at hit;obtain ⟨u,one,tail⟩:=hit
    obtain ⟨y,rfl⟩:=witness v r g j s u one
    by_cases hole : j=holeOf v r
    · exact ih _ (j+1) (by omega) (cursor_after cur (by omega) y) _ (m.congr (hole_mem v r g j s y hole)) tail
    · exact ih _ (j+1) (by omega) (cursor_after cur (by omega) y) _
        (store origin s heap v r g j y small (by omega) (cur.live (by omega)) hole m) tail

theorem frame_level (origin s t : MachineState) (v : Fin 32) (r : Fin 5) (g : Nat) (small : g<65536)
    (st : Start v r g s) (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (level v r g s)) :
    ∃ h, MemoryAt origin t h :=
  frame_roll origin _ t v r g _ 0 small (by omega) (Cursor.start (begin_level v r g s small st)) heap
    (m.congr (setup_mem v r s)) hit

theorem content_level {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (v : Fin 32) (r : Fin 5) (g : Nat)
    (small : g<65536) (st : Start v r g s) (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedLevel o v r g s) (Replay.holedRow (65536+g) (width r) (holeOf v r) (fromOracle o td r heap) heap) := by
  have empty (b h : Nat) (f k : Heap) : partialRow b 0 h f k=k := by
    funext n;unfold partialRow;exact if_neg (by omega)
  have h:=roll_memory o td origin _ heap v r g (width r) 0 small (by omega) (Cursor.start (begin_level v r g s small st))
    (by rw [empty];exact m.congr (setup_mem v r s)) pairs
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
/-- Where the variant is with `left` stages to go: a stage's setup, or the variant's return jump (word 234). -/
def siteAt (v : Fin 32) (left : Nat) := if left=0 then OpeningCode.V+256*v.val+234 else setupPC v (stageAt left)
structure StageEntry (v : Fin 32) (g left : Nat) (s : MachineState) extends Common g s where
  pc : s.pc=wordPC (siteAt v left)
  src : 0< left → s.getReg (sourceReg (stageAt left))=wordAddress (sourceAt v (stageAt left) g)

private theorem startOf {v g i s} (st : StageEntry v g (i+1) s) : Start v (stageAt (i+1)) g s :=
  ⟨st.toCommon,by simpa only [siteAt,Nat.succ_ne_zero,ite_false] using st.pc,st.src (by omega)⟩

set_option maxHeartbeats 4000000 in
private theorem links : ∀ v : Fin 32, ∀ i : Fin 5, finish v (stageAt (i.val+1))=siteAt v i.val ∧
    (0< i.val → sourceReg (stageAt i.val)=.x12) := by decide +kernel

private theorem links_address (v : Fin 32) (i : Fin 5) (g : Nat) (pos : 0< i.val) :
    target (stageAt (i.val+1)) g (endCell v (stageAt (i.val+1)))=sourceAt v (stageAt i.val) g := by
  fin_cases i <;> simp [stageAt,sourceAt,prevEnd,source,target,node,width,treeWord] at pos ⊢ <;> omega

private theorem nextStage {v g i s t} (small : g<65536) (hi : i<5) (st : StageEntry v g (i+1) s)
    (hit : t∈support (level v (stageAt (i+1)) g s)) :
    StageEntry v g i t ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
  have ⟨pc,addr,kept⟩:=post_level _ _ _ _ _ small (startOf st) hit
  let d : Fin 5:=⟨i,hi⟩
  refine ⟨⟨st.toCommon.congr kept,pc.trans (congrArg wordPC (links v d).1),?_⟩,kept⟩
  intro pos
  rw [(links v d).2 pos,←links_address v d g pos];exact addr

def stages (v : Fin 32) (g : Nat) : Nat → MachineState → Trace
  | 0,s => pure s
  | i+1,s => level v (stageAt (i+1)) g s >>= stages v g i
noncomputable def fixedStages (o : Oracle) (v : Fin 32) (g : Nat) : Nat → MachineState → MachineState
  | 0,s => s
  | i+1,s => fixedStages o v g i (fixedLevel o v (stageAt (i+1)) g s)
def groupSteps (v : Fin 32) : Nat → Nat
  | 0 => 0 | i+1 => levelSteps v (stageAt (i+1))+groupSteps v i
def groupCalls (v : Fin 32) : Nat → Nat
  | 0 => 0 | i+1 => levelCalls v (stageAt (i+1))+groupCalls v i
set_option maxHeartbeats 4000000 in
theorem group_cost : ∀ v : Fin 32, groupSteps v 5=231 ∧ groupCalls v 5=57 := by decide +kernel

theorem run_stages (v : Fin 32) (g i : Nat) (s : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry v g i s) :
    Runs image s (stages v g i s) (groupSteps v i) (groupCalls v i) := by
  induction i generalizing s with
  | zero => simp [Runs,stages,groupSteps,groupCalls,Execution.charge]
  | succ i ih =>
    apply compose (run_level _ _ _ _ small (startOf st))
    intro t h;exact ih t (by omega) (nextStage small (by omega) st h).1

theorem post_stages (v : Fin 32) (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry v g i s)
    (hit : t∈support (stages v g i s)) :
    t.pc=wordPC (OpeningCode.V+256*v.val+234) ∧ ∀ q, q∉modified → t.getReg q=s.getReg q := by
  induction i generalizing s with
  | zero =>
    simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t
    exact ⟨st.pc,fun _ _ => rfl⟩
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    have ⟨c,regs⟩:=nextStage small (by omega) st h
    have ⟨pc,kept⟩:=ih u (by omega) c more
    exact ⟨pc,fun q ok => (kept q ok).trans (regs q ok)⟩

/-- The index cursor across the stages: unchanged. -/
theorem stages_index (v : Fin 32) (g i : Nat) (s t : MachineState) (small : g<65536) (hi : i≤5) (st : StageEntry v g i s)
    (hit : t∈support (stages v g i s)) : t.getReg .x17=s.getReg .x17 := by
  induction i generalizing s with
  | zero =>
    simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t;rfl
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    have here_:=level_index _ _ _ _ _ small (startOf st) h
    have rest:=ih u (by omega) (nextStage small (by omega) st h).1 more
    rw [rest,here_]

theorem counted_stages (o : Oracle) (v : Fin 32) (g i : Nat) (s : MachineState) :
    o.run (stages v g i s)=pure (fixedStages o v g i s,groupCalls v i) := by
  induction i generalizing s with
  | zero => exact oracle_run_pure ..
  | succ i ih => rw [stages,oracle_run_bind,counted_level,pure_bind];dsimp only;rw [ih,pure_bind] <;> rfl

theorem arbitrary_stages (origin s t : MachineState) (v : Fin 32) (g i : Nat) (small : g<65536) (hi : i≤5) (st : StageEntry v g i s)
    (heap : Heap) (m : MemoryAt origin s heap) (hit : t∈support (stages v g i s)) : ∃ h, MemoryAt origin t h := by
  induction i generalizing s heap with
  | zero => simp only [stages,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,m⟩
  | succ i ih =>
    rw [stages,mem_support_bind_iff] at hit;obtain ⟨u,h,more⟩:=hit
    obtain ⟨data_,state⟩:=frame_level origin s u _ _ g small (startOf st) heap m h
    exact ih _ (by omega) (nextStage small (by omega) st h).1 data_ state more

def updated {w : Nat} (o : Oracle) (td : BitVec w) (v : Fin 32) (g : Nat) : Nat → Heap → Heap
  | 0,heap => heap
  | i+1,heap => updated o td v g i (Replay.holedRow (65536+g) (width (stageAt (i+1))) (holeOf v (stageAt (i+1)))
      (fromOracle o td (stageAt (i+1)) heap) heap)
theorem update_group {w : Nat} (o : Oracle) (td : BitVec w) (v : Fin 32) (g : Nat) (heap : Heap) :
    updated o td v g 5 heap=Replay.holedGroup (fun n => TwoPermutationPrototype.RV64.projectReply (o.compression (serializedPair td (n-2097152))))
      (Replay.parent o) (65536+g) v.val heap := rfl

theorem fixed_stages_memory {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (v : Fin 32) (g i : Nat)
    (small : g<65536) (hi : i≤5) (st : StageEntry v g i s) (heap : Heap)
    (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedStages o v g i s) (updated o td v g i heap) := by
  induction i generalizing s heap with
  | zero => exact m
  | succ i ih =>
    let r:=stageAt (i+1)
    let t:=fixedLevel o v r g s
    have hit : t∈support (level v r g s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (t,levelCalls v r)
      change (_,_)∈support (o.run (level v r g s));rw [counted_level];simp [t]
    exact ih t (by omega) (nextStage small (by omega) st hit).1 _ (content_level o td origin s v r g small (startOf st) heap m pairs)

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
  indexPtr : s.getReg .x17+BitVec.ofNat 64 (8*(copyOf left).val)=indexAt j
  endPtr : s.getReg .x31=indexAt (j+left)
  pairBase : s.getReg .x28=4831842472
  pairBase1 : s.getReg .x20=4831844520
  stride : s.getReg .x30=2048
  stride2 : s.getReg .x4=4096
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (target i 0 0)
  basesPlus : ∀ i : Fin 5, s.getReg (basePlusReg i)=wordAddress (target i 0 1)
  table : s.getReg .x3=wordPC OpeningCode.V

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

private theorem site_five (v : Fin 32) : siteAt v 5=setupPC v 0 := rfl

private theorem loop_copy (left : Nat) : loopPC (left+1)=wordPC (copyPC (copyOf (left+1))) := by
  simp only [loopPC,Nat.succ_ne_zero,ite_false]

private theorem valid_at (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s) :
    accessValid (s.getReg .x17+BitVec.ofNat 64 (8*(copyOf (left+1)).val)) 8=true := by
  rw [st.indexPtr];unfold GroupedOpening.indexAt
  apply Opening.aligned_access
  · omega
  · change 9395245088+8*j+8≤68719476736;omega

private theorem at_group (i : Index) (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    StageEntry (variantOf i) (groupId i) 5 (indexed (copyOf (left+1)) (variantOf i) s) := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  have ⟨q,a⟩:=index_regs c s i (by rw [st.indexPtr];exact v) st.pairBase st.pairBase1
  have p : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have pc:=(index_run c i s p (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).2.1
  exact ⟨⟨q,(index_keep c vf s _ (by decide) (by decide) (by decide) (by decide)).trans st.mode,
    (index_keep c vf s _ (by decide) (by decide) (by decide) (by decide)).trans st.size,
    (index_keep c vf s _ (by decide) (by decide) (by decide) (by decide)).trans st.kind,
    (index_keep c vf s _ (by decide) (by decide) (by decide) (by decide)).trans st.stride,
    (index_keep c vf s _ (by decide) (by decide) (by decide) (by decide)).trans st.stride2,
    fun k => (index_keep c vf s _ (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide)).trans (st.bases k),
    fun k => (index_keep c vf s _ (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
      (by fin_cases k <;> decide)).trans (st.basesPlus k)⟩,
    pc.trans (congrArg wordPC (site_five _).symm),fun _ => by simpa [sourceReg,sourceAt,stageAt,groupId] using a⟩

/-- The variant's last word (234) returns to the next copy (or, from copy `K-1`, to the latch). -/
def ret (t : MachineState) := execInstrBr t (.JALR .x0 .x1 0)

private theorem back_code : ∀ u : Fin 32, (OpeningCode.variantRest u.val)[234]?.getD .EBREAK=.JALR .x0 .x1 0 := by
  decide +kernel

private theorem back_run (v : Fin 32) (t : MachineState) (pc : t.pc=wordPC (OpeningCode.V+256*v.val+234)) :
    Runs image t (Pure.pure (ret t)) 1 0 := by
  have code := OpeningCode.fetchVariant v.val 234 v.isLt (by decide) t pc
  rw [back_code v] at code
  apply deterministic;intro fuel
  rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code rfl] <;> rfl

private theorem back_pc (t : MachineState) (n : Nat) (h : t.getReg .x1=wordPC n) : (ret t).pc=wordPC n := by
  change (t.getReg .x1+signExtend12 0) &&& ~~~1#64=_
  have z : signExtend12 (0 : BitVec 12)=0#64 := rfl
  rw [h,z,BitVec.add_zero,even_pc]

def finishCopy (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) := if c.val=127 then latched t left else t

def one (i : Index) (left : Nat) (s : MachineState) : Trace := do
  let t ← stages (variantOf i) (groupId i) 5 (indexed (copyOf left) (variantOf i) s)
  return finishCopy (copyOf left) (ret t) left

noncomputable def fixedOne (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :=
  finishCopy (copyOf left) (ret (fixedStages o (variantOf i) (groupId i) 5 (indexed (copyOf left) (variantOf i) s))) left

def stepCost (left : Nat) := if left%128=1 then 240+latchSteps left else 240

theorem one_counted (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :
    o.run (one i left s)=pure (fixedOne o i left s,57) := by
  rw [one,oracle_run_bind,counted_stages,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,(group_cost _).2,fixedOne]

theorem finish_mem (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) : (finishCopy c t left).mem=t.mem := by
  unfold finishCopy;split <;> rfl

private theorem link_after (i : Index) (s t : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (hit : t∈support (stages (variantOf i) (groupId i) 5 (indexed (copyOf (left+1)) (variantOf i) s))) :
    t.pc=wordPC (OpeningCode.V+256*(variantOf i).val+234) ∧ (ret t).pc=wordPC (copyPC (copyOf (left+1))+5) ∧
      ∀ q, q∉modified → t.getReg q=(indexed (copyOf (left+1)) (variantOf i) s).getReg q := by
  let c:=copyOf (left+1)
  have ent:=at_group i s j left bound st v
  have ⟨last,reg⟩:=post_stages _ _ 5 _ t (group_bound i) (by decide) ent hit
  have p : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have link:=(index_run c i s p (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).2.2
  refine ⟨last,back_pc t _ ?_,reg⟩
  rw [reg .x1 (by decide),index_link];exact link

theorem one_run (i : Index) (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    Runs image s (one i (left+1) s) (stepCost (left+1)) 57 := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  have pc : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have a:=(index_run c i s pc (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).1
  have ent:=at_group i s j left bound st v
  have b:=run_stages _ (groupId i) 5 (indexed c vf s) (group_bound i) (by decide) ent
  by_cases three : c.val=127
  · have cl:=copy_last left three
    have cc:= compose (next:=fun t => Pure.pure (finishCopy c (ret t) (left+1))) b (by
      intro t hit
      have ⟨last,bpc,reg⟩:=link_after i s t j left bound st v hit
      have moved:=stages_index _ _ 5 _ t (group_bound i) (by decide) ent hit
      have last' : (ret t).pc=wordPC 13140 := by rw [bpc];simp only [copyPC,c] at three ⊢;rw [three]
      have idx : (bumped (ret t)).getReg .x17=GroupedOpening.indexAt (j+1) := by
        change t.getReg .x17+signExtend12 (1024 : BitVec 12)=_
        rw [moved,index_keep _ _ _ .x17 (by decide) (by decide) (by decide) (by decide)]
        have h:=cursor_step _ j 127 (by simpa only [c,three] using st.indexPtr)
        rw [show signExtend12 (1024 : BitVec 12)=BitVec.ofNat 64 (8*(127+1)) from rfl];exact h
      have r:=latch_run (ret t) j (left+1) last' idx ((reg .x31 (by decide)).trans
        ((index_keep _ _ _ _ (by decide) (by decide) (by decide) (by decide)).trans st.endPtr)) (by omega) bound cl.1
      have rb:=back_run _ t last
      have both:=compose (next:=fun _ => Pure.pure (latched (ret t) (left+1))) rb
        (by intro u h;simp only [support_pure,Set.mem_singleton_iff] at h;subst u;exact r)
      simpa only [finishCopy,three,ite_true,pure_bind] using both)
    have d:=compose (next:=fun _ => one i (left+1) s) a (by
      intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact cc)
    have e : stepCost (left+1)=8+(231+(1+latchSteps (left+1))) := by
      unfold stepCost;rw [if_pos (copy_last left three).1];omega
    rw [e];simpa only [one,pure_bind,(group_cost _).1,(group_cost _).2,Nat.zero_add,Nat.add_zero] using d
  · have cc:= compose (next:=fun t => Pure.pure (finishCopy c (ret t) (left+1))) b (by
      intro t hit
      have ⟨last,_,_⟩:=link_after i s t j left bound st v hit
      simp only [finishCopy,three,ite_false]
      exact back_run _ t last)
    have d:=compose (next:=fun _ => one i (left+1) s) a (by
      intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact cc)
    have e : stepCost (left+1)=8+(231+1) := by
      unfold stepCost;apply if_neg;intro h;apply three;show (copyOf (left+1)).val=127;simp only [copyOf];omega
    rw [e];simpa only [one,pure_bind,(group_cost _).1,(group_cost _).2,Nat.zero_add,Nat.add_zero] using d

def positionWrites : List Reg := [.x7,.x10,.x12,.x17,.x29,.x1]
theorem one_post (i : Index) (s t : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (hit : t∈support (one i (left+1) s)) :
    LoopAt (j+1) left t ∧ ∀ q, q∉positionWrites → t.getReg q=s.getReg q := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  have ent:=at_group i s j left bound st v
  have ⟨_,bpc,reg⟩:=link_after i s u j left bound st v seen
  have moved:=stages_index _ _ 5 _ u (group_bound i) (by decide) ent seen
  have kept (q : Reg) (q7 : Reg.x7≠q) (q10 : Reg.x10≠q) (q29 : Reg.x29≠q) (q1 : Reg.x1≠q) (qm : q∉modified) :
      u.getReg q=s.getReg q := (reg q qm).trans (index_keep _ _ _ q q7 q10 q29 q1)
  have u17 : u.getReg .x17=s.getReg .x17 := moved.trans (index_keep _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  have keepEnd (q : Reg) (ok : q∉positionWrites) : (finishCopy c (ret u) (left+1)).getReg q=s.getReg q := by
    have flags : ∀ x : Reg, x∉positionWrites →
        Reg.x17≠x ∧ Reg.x7≠x ∧ Reg.x10≠x ∧ Reg.x29≠x ∧ Reg.x1≠x ∧ x∉modified := by intro x;cases x <;> decide +kernel
    obtain ⟨a,c',d,e,f,g⟩:=flags q ok
    have base : (finishCopy c (ret u) (left+1)).getReg q=u.getReg q := by
      unfold finishCopy;split
      · exact latch_reg (ret u) _ q (Ne.symm a)
      · rfl
    exact base.trans (kept q c' d e f g)
  have pcEnd : (finishCopy c (ret u) (left+1)).pc=loopPC left := by
    unfold finishCopy;split
    · rfl
    · rename_i three
      have cn:=copy_next left (by have := (copyOf (left+1)).isLt;simp only [OpeningCode.K] at this;omega)
      rw [bpc];simp only [loopPC,Nat.ne_of_gt cn.1,ite_false,copyPC,cn.2];apply congrArg;have := cn.2;omega
  have idxEnd : (finishCopy c (ret u) (left+1)).getReg .x17+BitVec.ofNat 64 (8*(copyOf left).val)=indexAt (j+1) := by
    unfold finishCopy;split
    · rename_i three
      have cl:=copy_last left three
      rw [latch_index,show (ret u).getReg .x17=u.getReg .x17 from rfl,u17,cl.2]
      have h:=cursor_step _ j 127 (by simpa only [c,three] using st.indexPtr)
      rw [show (BitVec.ofNat 64 (8*0) : Word)=0#64 from rfl,BitVec.add_zero,
        show (1024 : Word)=BitVec.ofNat 64 (8*(127+1)) from rfl];exact h
    · rename_i three
      have cn:=copy_next left (by have := (copyOf (left+1)).isLt;simp only [OpeningCode.K] at this;omega)
      rw [show (ret u).getReg .x17=u.getReg .x17 from rfl,u17,cn.2];exact cursor_step _ j _ st.indexPtr
  refine ⟨⟨pcEnd,idxEnd,?_,(keepEnd _ (by decide)).trans st.pairBase,(keepEnd _ (by decide)).trans st.pairBase1,
    (keepEnd _ (by decide)).trans st.stride,(keepEnd _ (by decide)).trans st.stride2,
    (keepEnd _ (by decide)).trans st.mode,(keepEnd _ (by decide)).trans st.size,(keepEnd _ (by decide)).trans st.kind,
    fun k => (keepEnd _ (by fin_cases k <;> decide)).trans (st.bases k),
    fun k => (keepEnd _ (by fin_cases k <;> decide)).trans (st.basesPlus k),
    (keepEnd _ (by decide)).trans st.table⟩,keepEnd⟩
  rw [keepEnd _ (by decide),st.endPtr,show j+(left+1)=j+1+left by omega]

theorem one_frame (origin s t : MachineState) (i : Index) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (one i (left+1) s)) : ∃ h, MemoryAt origin t h := by
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  obtain ⟨h,vh⟩:=arbitrary_stages origin _ u _ _ 5 (group_bound i) (by decide) (at_group i s j left bound st v) heap
    (m.congr (index_mem _ _ s)) seen
  exact ⟨h,vh.congr ((finish_mem ..).trans rfl)⟩

theorem fixed_one {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (i : Index) (j left : Nat)
    (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedOne o i (left+1) s) (Replay.holedGroup (fun n => TwoPermutationPrototype.RV64.projectReply (o.compression (serializedPair td (n-2097152))))
      (Replay.parent o) (Replay.groupOf i) (Replay.pathOf i) heap) :=
  (fixed_stages_memory o td origin _ _ (groupId i) 5 (group_bound i) (by decide)
    (at_group i s j left bound st v) heap (m.congr (index_mem _ _ s)) pairs).congr ((finish_mem ..).trans rfl)

end CommitGolfCandidate.W64.ReplayStep
