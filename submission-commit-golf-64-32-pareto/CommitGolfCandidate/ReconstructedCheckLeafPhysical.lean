import CommitGolfCandidate.ReconstructedCheckLeafGeometry
import CommitGolfCandidate.ReconstructedYCheckLeafWords

namespace CommitGolfCandidate.Reconstruction.CheckLeafPhysical
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding Binding.Machine CheckValues CheckOracleMemory CheckRecorded CheckLeafCall CheckLeafGeometry
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
set_option maxRecDepth 18000
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048

structure Called (s : MachineState) (g : Geometry) (idx : Index) (n : Words 2) (msg : Words 32) : Prop where
  pc : s.pc=CommitBlocks.addr 197
  fp : s.getReg .x8=BitVec.ofNat 64 (g.frame+2400)
  value : s.getReg .x13=BitVec.ofNat 64 g.message
  copyBegin : s.getReg .x6=BitVec.ofNat 64 (g.frame+72)
  copyEnd : s.getReg .x7=BitVec.ofNat 64 (g.frame+328)
  cursor : s.getReg .x17=BitVec.ofNat 64 (g.frame+72)
  index : s.getReg .x16=BitVec.ofNat 64 idx.val
  nonceLow : s.getReg .x14=n 0
  nonceHigh : s.getReg .x15=n 1
  data : ∀ i : Fin 32, s.getMem (BitVec.ofNat 64 (g.message+8*i.val))=msg i
  marker : s.getMem (BitVec.ofNat 64 (g.frame+16))=3633

def callerSaved : List Reg := [.x1,.x2,.x3,.x4,.x9,.x19,.x20,.x21,.x22,.x23,.x24,.x26,.x28,.x29,.x30,.x31]
def savedUpper := Term.bin .bitAnd (.reg .x10) (.lit 63)
def lowHalf (r : Reg) := Term.bin .shr (.bin .shl (.reg r) (.lit 32)) (.lit 32)

structure Post (s t : MachineState) (g : Geometry) (leaf : BitVec 256) : Prop where
  pc : t.pc=CommitBlocks.addr 238
  low : t.getReg .x12=leaf.extractLsb' 0 64
  mid : t.getReg .x13=leaf.extractLsb' 64 64
  upper : t.getReg .x14=leaf.extractLsb' 128 64
  high : t.getReg .x11=leaf.extractLsb' 192 64
  saved : ∀ r∈callerSaved,t.getReg r=s.getReg r
  fp : t.getReg .x8=s.getReg .x8
  headLow : t.getReg .x25=(s.getReg .x11 <<< (32 : Nat)) >>> (32 : Nat)
  headThird : t.getReg .x18=(s.getReg .x12 <<< (32 : Nat)) >>> (32 : Nat)
  headHigh : t.getReg .x27=s.getReg .x10 &&& 63#64
  frame : ∀ p, (∀ i : Fin 300, p≠BitVec.ofNat 64 (g.frame+8*i.val)) → t.getMem p=s.getMem p
  compactFrame : ∀ p, (∀ i : Fin 300, 40≤8*i.val→8*i.val<2288→p≠BitVec.ofNat 64 (g.frame+8*i.val)) → t.getMem p=s.getMem p

private theorem outside (e : Env) (p : Word) (xs : Writes) (h : ∀ w∈xs,p≠physical e w.1) :
    memory e p xs=e.initial.getMem p := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨a,v⟩:=x
    rw [memory,ite_eq_right (h (a,v) (by simp))]
    exact ih (fun w k=>h _ (List.mem_cons_of_mem _ k))

/-- The Y leaf block (check words 197..237: the 32-word value copy loop, the three header extractions and
31 straight words with two compressions and one permutation; 196 steps as in F1) on arbitrary actual ABI data
and an arbitrary fixed public oracle. Its three public rows are available for position binding.
Model: the F1 proof of this theorem (`CheckLeaf.positive` via `CheckLeafPlan`/`CheckLeafWords`/
`CheckLeafGeometry.layout`), with a new symbolic plan for words 207..237. -/
theorem positive (o : Oracle) (s : MachineState) (g : Geometry) (placed : Placed g)
    (idx : Index) (n : Words 2) (msg : Words 32) (h : Called s g idx n msg) :
    ∃ t, Segment o 196 s t (CheckLeaf.rows o idx n msg) ∧
      Post s t g (leafDigestW 240 (leafReply o idx n msg)) := by
  let e := YCheckLeafWords.yenv g s o idx n msg
  have src : YCheckLeafWords.Source g s idx n msg := ⟨h.index,h.nonceLow,h.nonceHigh,h.data⟩
  have lay := YCheckLeafWords.layout g placed s h.marker o idx n msg
  have fr := placed.frameRoom
  have fa := placed.frameA
  have frame_loc (l : Loc) (k : Nat) (hl : l=CheckParentRun.loc 1 k) (hk : k≤2400) : (physical e l).toNat=g.frame+k ∧
      (physical e l).toNat%8=(g.frame+k)%8 := by
    rw [hl,YCheckLeafWords.phys_loc _ _ _ _ _ _ _ _ (by omega)]
    change (BitVec.ofNat 64 (g.frame+k)).toNat=_ ∧ (BitVec.ofNat 64 (g.frame+k)).toNat%8=_
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at fr;omega)]
    exact ⟨rfl,rfl⟩
  have init : Matches e YCheckLeafPlan.start s := by
    refine ⟨h.pc,?_,fun _=>rfl⟩
    intro r
    cases r <;> try rfl
    all_goals
      simp only [YCheckLeafPlan.start,State.get,ite_false,reduceCtorEq,Term.val,CheckParentRun.ptr,e]
      rw [YCheckLeafWords.phys_loc _ _ _ _ _ _ _ _ (by decide)]
    all_goals first | exact h.fp | exact h.value | exact h.copyBegin | exact h.copyEnd | exact h.cursor
  have safe0 : Safe YCheckLeafPlan.table YCheckLeafPlan.start.writes := by intro a h;cases h
  have run := YCheckLeafImage.run_sound o e YCheckLeafPlan.table lay YCheckLeafImage.lookup YCheckLeafImage.decoded
  have get_state {α : Type} (x : Option α) (default : α) (h : x.isSome=true) : x=some (x.getD default) := by
    cases x <;> simp_all
  have inOK : ∀ q : Fin 2, (∀ i : Fin 8, YCheckLeafPlan.table.allowed (atIndex (YCheckLeafPlan.carg q) i)=true) ∧
      (∀ i : Fin 4, YCheckLeafPlan.table.allowed (atIndex (YCheckLeafPlan.cdst q) i)=true) := by decide
  obtain ⟨a,one,ma,sa,pc₁⟩ := run (CommitBlocks.addr 212) 185 YCheckLeafPlan.start s init safe0 YCheckLeafPlan.first
    (by unfold YCheckLeafPlan.first;exact get_state YCheckLeafPlan.firstRun ⟨0,YCheckLeafPlan.start⟩ YCheckLeafPlan.firstReceipt.1)
  obtain ⟨b,two,mb,sb⟩ := YCheckLeafWords.compress_step o e lay 0 (yQKey (yEntryOf msg)) 4 _ a ma sa
    (pc₁.trans rfl) YCheckLeafPlan.firstReceipt.2.2 (YCheckLeafWords.q_inputs g placed s o idx n msg src)
    (fun _ _=>rfl) (by rw [(frame_loc (YCheckLeafPlan.carg 0) 72 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc (YCheckLeafPlan.cdst 0) 56 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc (YCheckLeafPlan.carg 0) 72 rfl (by decide)).2];omega) (by rw [(frame_loc (YCheckLeafPlan.cdst 0) 56 rfl (by decide)).2];omega)
    (inOK 0).1 (inOK 0).2
  obtain ⟨c,three,mc,sc,pc₂⟩ := run (CommitBlocks.addr 215) 5 _ b mb sb YCheckLeafPlan.second
    (by unfold YCheckLeafPlan.second;exact get_state YCheckLeafPlan.secondRun ⟨0,YCheckLeafPlan.start⟩ YCheckLeafPlan.secondReceipt.1)
  obtain ⟨u,four,mu,su⟩ := YCheckLeafWords.compress_step o e lay 1 (yRKey (yEntryOf msg)) 5 _ c mc sc
    (pc₂.trans rfl) YCheckLeafPlan.secondReceipt.2.2 (YCheckLeafWords.r_inputs g placed s o idx n msg src)
    (fun _ _=>rfl) (by rw [(frame_loc (YCheckLeafPlan.carg 1) 264 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc (YCheckLeafPlan.cdst 1) 88 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc (YCheckLeafPlan.carg 1) 264 rfl (by decide)).2];omega) (by rw [(frame_loc (YCheckLeafPlan.cdst 1) 88 rfl (by decide)).2];omega)
    (inOK 1).1 (inOK 1).2
  obtain ⟨v,five,mv,sv,pc₃⟩ := run (CommitBlocks.addr 227) 15 _ u mu su YCheckLeafPlan.third
    (by unfold YCheckLeafPlan.third;exact get_state YCheckLeafPlan.thirdRun ⟨0,YCheckLeafPlan.start⟩ YCheckLeafPlan.thirdReceipt.1)
  obtain ⟨w,six,mw,sw⟩ := YCheckLeafWords.perm_step o e lay (yInput o.compression idx (ySaltOf n) (yEntryOf msg)) 6 _ v mv sv
    (pc₃.trans rfl) YCheckLeafPlan.thirdReceipt.2.2 (YCheckLeafWords.window_inputs g placed s o idx n msg src)
    (fun _ _=>rfl) (by rw [(frame_loc YCheckLeafPlan.parg 64 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc YCheckLeafPlan.pdst 2088 rfl (by decide)).1];unfold MEMORY_BYTES at fr ⊢;omega)
    (by rw [(frame_loc YCheckLeafPlan.parg 64 rfl (by decide)).2];omega) (by rw [(frame_loc YCheckLeafPlan.pdst 2088 rfl (by decide)).2];omega)
  obtain ⟨t,seven,mt,st,last⟩ := run (CommitBlocks.addr 238) 12 _ w mw sw YCheckLeafPlan.fourth
    (by unfold YCheckLeafPlan.fourth;exact get_state YCheckLeafPlan.fourthRun ⟨0,YCheckLeafPlan.start⟩ YCheckLeafPlan.fourthReceipt.1)
  have all := compose (compose (compose (compose (compose (compose one two) three) four) five) six) seven
  rw [YCheckLeafPlan.firstReceipt.2.1,YCheckLeafPlan.secondReceipt.2.1,YCheckLeafPlan.thirdReceipt.2.1,
    YCheckLeafPlan.fourthReceipt.2.1] at all
  obtain ⟨d0,d1,d2,d3,writes,limited,fp8,hl,ht,hh,regs⟩ := YCheckLeafPlan.fourthReceipt.2.2
  have dig := YCheckLeafWords.digest_words o e idx n msg (fun _ _=>rfl) (fun _ _=>rfl)
  have narrowFrame (p : Word) (fresh : ∀ i : Fin 300,40≤8*i.val→8*i.val<2288→p≠BitVec.ofNat 64 (g.frame+8*i.val)) :
      t.getMem p=s.getMem p := by
    rw [mt.mem,outside e p _];rfl
    intro x mem
    have inside:=limited x mem
    have reg:=writes x mem
    have ok:=st x mem
    obtain ⟨⟨r,w⟩,v⟩:=x;change r=1 at reg;subst r
    change (decide (w.toNat%8=0) && decide (w.toNat<2400))=true at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    change p≠BitVec.ofNat 64 g.frame+w
    have pos : w=BitVec.ofNat 64 (8*(w.toNat/8)) := by rw [show 8*(w.toNat/8)=w.toNat by omega];simp
    rw [pos,←BitVec.ofNat_add];exact fresh ⟨_,by omega⟩ (by change 40≤8*(w.toNat/8);change 40≤w.toNat ∧ _ at inside;omega) (by change 8*(w.toNat/8)<2288;change _ ∧ w.toNat<2288 at inside;omega)
  refine ⟨t,all,⟨last,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun p far=>narrowFrame p (fun j _ _=>far j),narrowFrame⟩⟩
  · rw [mt.regs .x12,d0];exact dig 0
  · rw [mt.regs .x13,d1];exact dig 1
  · rw [mt.regs .x14,d2];exact dig 2
  · rw [mt.regs .x11,d3];exact dig 3
  · intro r mem;rw [mt.regs,regs r mem];rfl
  · rw [mt.regs,fp8];change physical e (CheckParentRun.loc 1 2400)=_
    rw [YCheckLeafWords.phys_loc _ _ _ _ _ _ _ _ (by decide)];exact h.fp.symm
  · rw [mt.regs,hl];rfl
  · rw [mt.regs,ht];rfl
  · rw [mt.regs,hh];rfl

end CommitGolfCandidate.Reconstruction.CheckLeafPhysical
