import CommitGolfCandidate.W64ReplayScratch
import CommitGolfCandidate.W64ReplayMachine
import CommitGolfCandidate.Layout2Records

-- W64ReplayPosition
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open TwoPermutationPrototype.GroupedOpening (indexAt)
open Seg ReplayRow
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def modified : List Reg := [.x10,.x12]

def path (v : Fin 64) : Fin 32 := ⟨v.val%32, Nat.mod_lt _ (by decide)⟩
def side (g : Nat) : Fin 2 := ⟨g%2, Nat.mod_lt _ (by decide)⟩

structure StageEntry (v : Fin 64) (g : Nat) (s : MachineState) : Prop where
  parity : v.val/32=g%2
  regs : Ready g init s
  pc : s.pc=wordPC (OpeningCode.V+256*v.val+5)

def stages (v : Fin 64) (g : Nat) := roll g init (plan (path v))
noncomputable def fixedStages (o : Oracle) (v : Fin 64) (g : Nat) := evaluated o g init (plan (path v))

private theorem run_stages (v : Fin 64) (g : Nat) (s : MachineState) (small : g<65536) (ent : StageEntry v g s) :
    Runs image s (stages v g s) 113 30 := by
  have ls : Listed image s.pc (code (g%2) init (plan (path v))) := by
    intro j hj t pc
    have size : (code (g%2) init (plan (path v))).length=113 := (plan_size (path v) (side g)).2
    have f:=OpeningCode.fetchVariant v.val (5+j) v.isLt (by omega) t (by
      rw [pc,ent.pc,OpeningCode.wpc_succ,Nat.add_assoc])
    have e : (OpeningCode.variantRest v.val)[5+j]?=(code (g%2) init (plan (path v)))[j]? := by
      simp only [OpeningCode.variantRest,ent.parity,path,List.append_assoc,List.getElem?_append_right (show
        ([Instr.ANDI .x7 .x7 3840,.SLLI .x29 .x7 8,.ADD .x29 .x29 .x28,.SRLI .x2 .x7 3,.ADD .x2 (centerReg (g%2)) .x2] : List Instr).length≤5+j by simp),
        List.length_cons,List.length_nil,Nat.add_sub_cancel_left]
      exact List.getElem?_append_left hj
    rw [e,List.getElem?_eq_getElem hj] at f;exact f
  exact (plan_size (path v) (side g)).1 ▸ (plan_size (path v) (side g)).2 ▸ roll_run small ent.regs (plan_ok (path v)) ls

private theorem counted_stages (o : Oracle) (v : Fin 64) (g : Nat) (s : MachineState) :
    o.run (stages v g s)=pure (fixedStages o v g s,30) := by
  simpa only [(plan_size (path v) (side g)).1,stages,fixedStages] using roll_counted o g init (plan (path v)) s

structure LoopAt (j left : Nat) (s : MachineState) : Prop where
  pc : s.pc=loopPC left
  indexPtr : s.getReg .x17+BitVec.ofNat 64 (8*(copyOf left).val)=indexAt j
  endPtr : s.getReg .x31=indexAt (j+left)
  pairBase : s.getReg .x28=4831873192
  pairBase1 : s.getReg .x20=28672
  stride : s.getReg .x30=32768
  stride2 : s.getReg .x4=4096
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  bases : ∀ i : Fin 5, s.getReg (baseReg i)=wordAddress (treeWord (node 0 i 0))
  basesPlus : ∀ i : Fin 5, s.getReg (strideReg (i.val+2))=BitVec.ofNat 64 (4096*(i.val+2))
  table : s.getReg .x3=wordPC OpeningCode.V
  evenBase : s.getReg .x9=4437053472
  oddBase : s.getReg .x8=4439674912
  innerStep : s.getReg .x24=5242880
  outerStep : s.getReg .x22=145227776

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
    StageEntry (variantOf i) (groupId i) (indexed (copyOf (left+1)) (variantOf i) s) := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  have ⟨q,cached,a⟩:=index_regs c s i (by rw [st.indexPtr];exact v) st.pairBase st.evenBase st.oddBase
  have p : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have pc:=(index_run c i s p (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).2.1
  have keep (r : Reg) (h : r∉[Reg.x7,.x2,.x29,.x1]) : (indexed c vf s).getReg r=s.getReg r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact index_keep c vf s r (Ne.symm h.1) (Ne.symm h.2.1) (Ne.symm h.2.2.1) (Ne.symm h.2.2.2)
  refine ⟨by simp only [variantOf,groupId];omega,⟨⟨q,cached,
    (keep _ (by decide)).trans st.innerStep,(keep _ (by decide)).trans st.outerStep,a,(keep _ (by decide)).trans st.mode,(keep _ (by decide)).trans st.size,
    (keep _ (by decide)).trans st.kind,?_,?_⟩,by simp [init],by simp [init]⟩,pc⟩
  · intro k hk;exact (keep _ (by interval_cases k <;> decide)).trans (st.bases ⟨k,hk⟩)
  · intro k hk;apply (keep _ (by interval_cases k <;> decide)).trans
    interval_cases k
    · rfl
    · exact st.stride2
    · exact st.basesPlus 0
    · exact st.basesPlus 1
    · exact st.basesPlus 2
    · exact st.basesPlus 3
    · exact st.basesPlus 4
    · exact st.pairBase1
    · exact st.stride

/-- The variant's last word (118) returns to the next copy (or, from copy `K-1`, to the latch). -/
def ret (t : MachineState) := execInstrBr t (.JALR .x0 .x1 0)

private theorem back_code : ∀ u : Fin 64, (OpeningCode.variantRest u.val)[118]?.getD .EBREAK=.JALR .x0 .x1 0 := by
  decide +kernel

private theorem back_run (v : Fin 64) (t : MachineState) (pc : t.pc=wordPC (OpeningCode.V+256*v.val+118)) :
    Runs image t (Pure.pure (ret t)) 1 0 := by
  have code := OpeningCode.fetchVariant v.val 118 v.isLt (by decide) t pc
  rw [back_code v] at code
  apply deterministic;intro fuel
  rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true code rfl] <;> rfl

private theorem back_pc (t : MachineState) (n : Nat) (h : t.getReg .x1=wordPC n) : (ret t).pc=wordPC n := by
  change (t.getReg .x1+signExtend12 0) &&& ~~~1#64=_
  have z : signExtend12 (0 : BitVec 12)=0#64 := rfl
  rw [h,z,BitVec.add_zero,even_pc]

def finishCopy (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) := if c.val=127 then latched t left else t

def one (i : Index) (left : Nat) (s : MachineState) : Trace := do
  let t ← stages (variantOf i) (groupId i) (indexed (copyOf left) (variantOf i) s)
  return finishCopy (copyOf left) (ret t) left

noncomputable def fixedOne (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :=
  finishCopy (copyOf left) (ret (fixedStages o (variantOf i) (groupId i) (indexed (copyOf left) (variantOf i) s))) left

def stepCost (left : Nat) := if left%128=1 then 124+latchSteps left else 124

theorem one_counted (o : Oracle) (i : Index) (left : Nat) (s : MachineState) :
    o.run (one i left s)=pure (fixedOne o i left s,30) := by
  rw [one,oracle_run_bind,counted_stages,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,fixedOne]

theorem finish_mem (c : Fin OpeningCode.K) (t : MachineState) (left : Nat) : (finishCopy c t left).mem=t.mem := by
  unfold finishCopy;split <;> rfl

private theorem link_after (i : Index) (s t : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (hit : t∈support (stages (variantOf i) (groupId i) (indexed (copyOf (left+1)) (variantOf i) s))) :
    t.pc=wordPC (OpeningCode.V+256*(variantOf i).val+118) ∧ (ret t).pc=wordPC (copyPC (copyOf (left+1))+5) ∧
      ∀ q, q∉modified → t.getReg q=(indexed (copyOf (left+1)) (variantOf i) s).getReg q := by
  let c:=copyOf (left+1)
  have ent:=at_group i s j left bound st v
  have ⟨last,reg⟩:=roll_post (group_bound i) ent.regs (plan_ok (path (variantOf i))) hit
  have size : (code (groupId i%2) init (plan (path (variantOf i)))).length=113 := (plan_size (path (variantOf i)) (side (groupId i))).2
  rw [ent.pc,size,OpeningCode.wpc_succ] at last
  have p : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have link:=(index_run c i s p (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).2.2
  refine ⟨last,back_pc t _ ?_,?_⟩
  · rw [reg .x1 (by decide) (by decide),index_link];exact link
  · intro q h;simp [modified] at h;exact reg q (Ne.symm h.1) (Ne.symm h.2)

theorem one_run (i : Index) (s : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216)
    (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) :
    Runs image s (one i (left+1) s) (stepCost (left+1)) 30 := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  have pc : s.pc=wordPC (copyPC c) := st.pc.trans (loop_copy left)
  have a:=(index_run c i s pc (valid_at s j left bound st) (by rw [st.indexPtr];exact v) st.table).1
  have ent:=at_group i s j left bound st v
  have b:=run_stages _ (groupId i) (indexed c vf s) (group_bound i) ent
  by_cases three : c.val=127
  · have cl:=copy_last left three
    have cc:= compose (next:=fun t => Pure.pure (finishCopy c (ret t) (left+1))) b (by
      intro t hit
      have ⟨last,bpc,reg⟩:=link_after i s t j left bound st v hit
      have moved:=reg .x17 (by decide)
      have last' : (ret t).pc=wordPC 13141 := by rw [bpc];simp only [copyPC,c] at three ⊢;rw [three]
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
    have e : stepCost (left+1)=10+(113+(1+latchSteps (left+1))) := by
      unfold stepCost;rw [if_pos (copy_last left three).1];omega
    rw [e];simpa only [one,pure_bind,Nat.zero_add,Nat.add_zero] using d
  · have cc:= compose (next:=fun t => Pure.pure (finishCopy c (ret t) (left+1))) b (by
      intro t hit
      have ⟨last,_,_⟩:=link_after i s t j left bound st v hit
      simp only [finishCopy,three,ite_false]
      exact back_run _ t last)
    have d:=compose (next:=fun _ => one i (left+1) s) a (by
      intro u hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst u;exact cc)
    have e : stepCost (left+1)=10+(113+1) := by
      unfold stepCost;apply if_neg;intro h;apply three;show (copyOf (left+1)).val=127;simp only [copyOf];omega
    rw [e];simpa only [one,pure_bind,Nat.zero_add,Nat.add_zero] using d

def positionWrites : List Reg := [.x2,.x7,.x10,.x12,.x17,.x29,.x1]
theorem one_post (i : Index) (s t : MachineState) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (hit : t∈support (one i (left+1) s)) :
    LoopAt (j+1) left t ∧ ∀ q, q∉positionWrites → t.getReg q=s.getReg q := by
  let c:=copyOf (left+1)
  let vf:=variantOf i
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  have ent:=at_group i s j left bound st v
  have ⟨_,bpc,reg⟩:=link_after i s u j left bound st v seen
  have moved:=reg .x17 (by decide)
  have kept (q : Reg) (q7 : Reg.x7≠q) (q2 : Reg.x2≠q) (q29 : Reg.x29≠q) (q1 : Reg.x1≠q) (qm : q∉modified) :
      u.getReg q=s.getReg q := (reg q qm).trans (index_keep _ _ _ q q7 q2 q29 q1)
  have u17 : u.getReg .x17=s.getReg .x17 := moved.trans (index_keep _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  have keepEnd (q : Reg) (ok : q∉positionWrites) : (finishCopy c (ret u) (left+1)).getReg q=s.getReg q := by
    have flags : ∀ x : Reg, x∉positionWrites →
        Reg.x17≠x ∧ Reg.x7≠x ∧ Reg.x2≠x ∧ Reg.x29≠x ∧ Reg.x1≠x ∧ x∉modified := by intro x;cases x <;> decide +kernel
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
    (keepEnd _ (by decide)).trans st.table,(keepEnd _ (by decide)).trans st.evenBase,
    (keepEnd _ (by decide)).trans st.oddBase,(keepEnd _ (by decide)).trans st.innerStep,
    (keepEnd _ (by decide)).trans st.outerStep⟩,keepEnd⟩
  rw [keepEnd _ (by decide),st.endPtr,show j+(left+1)=j+1+left by omega]

theorem one_frame (origin s t : MachineState) (i : Index) (j left : Nat) (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s)
    (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val) (heap : Heap) (m : MemoryAt origin s heap)
    (hit : t∈support (one i (left+1) s)) : ∃ h, MemoryAt origin t h := by
  simp only [one,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,seen,rfl⟩:=hit
  obtain ⟨h,vh⟩:=roll_frame (group_bound i) (at_group i s j left bound st v).regs (plan_ok (path (variantOf i)))
    (m.congr (index_mem _ _ s)) seen
  exact ⟨h,vh.congr ((finish_mem ..).trans rfl)⟩

theorem fixed_one {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState) (i : Index) (j left : Nat)
    (bound : j+(left+1)≤16777216) (st : LoopAt j (left+1) s) (v : s.getMem (indexAt j)=BitVec.ofNat 64 i.val)
    (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    MemoryAt origin (fixedOne o i (left+1) s) (install o td (groupId i) (i.val/8%32) heap) := by
  rw [show i.val/8%32=(path (variantOf i)).val by simp only [path,variantOf];omega]
  exact (roll_memory o td _ (group_bound i) (at_group i s j left bound st v).regs (plan_ok (path (variantOf i)))
    (m.congr (index_mem _ _ s)) pairs (by intro k lo hi h j flag eq;cases eq)).congr ((finish_mem ..).trans rfl)

end CommitGolfCandidate.W64.ReplayStep
