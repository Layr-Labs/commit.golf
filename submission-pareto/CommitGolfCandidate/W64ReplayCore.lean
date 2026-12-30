import CommitGolfCandidate.W64SymbolicBank
import CommitGolfCandidate.W64Slots
import CommitGolfCandidate.W64ReplayRow
import CommitGolfCandidate.W64LowBank
import CommitGolfCandidate.W64OpeningCode
import CommitGolfCandidate.GroupedEval
import CommitGolfCandidate.W64Pairs
import CommitGolfCandidate.TwoPermutationParent

/-! Postorder replay: only the previous two address registers can change
between jobs. A pivot in the group selects any odd pair by a single add/sub. -/
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow Straight Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev image := Artifact.submission.image .opening
abbrev Heap := Nat → BitVec 256
structure MemoryAt (origin s : MachineState) (heap : Heap) : Prop where
  nodes : ∀ n, n<4194304 → nodeDigest s n=heap n
  outside : ∀ a len, a+len≤2^64 → (a+len≤8*treeWord 0 ∨ 8*treeWord 4194304≤ a) →
    (a+len≤160 ∨ 352≤a) → readBuffer s a len=readBuffer origin a len

theorem MemoryAt.congr {origin s t heap} (h : MemoryAt origin s heap) (same : t.mem=s.mem) : MemoryAt origin t heap :=
  ⟨fun n bound => (read_buffer_memory_congr t s same _ _).trans (h.nodes n bound),
   fun a len cap sep low => (read_buffer_memory_congr t s same a len).trans (h.outside a len cap sep low)⟩

def pairWord (g j : Nat) := 603980309+8192*g+256*j
def pairOffset (g j : Nat) := 8*pairWord g j
def cacheIndex (g j : Nat) := 65536+g+Slots.stripe g (j/2)
def cacheWord (g j : Nat) := treeWord (cacheIndex g j)
def cachedVal {w : Nat} (td : BitVec w) (g j k : Nat) := td.extractLsb' (256*(cacheIndex g j+k)) 256

def bridgeIndex (g : Nat) := 65536+g+Slots.bridge g
def bridgeWord (g j : Nat) := treeWord (bridgeIndex g+j)
def bridgeVal {w : Nat} (td : BitVec w) (g j : Nat) := td.extractLsb' (256*(bridgeIndex g+j)) 256

def PairsAt (origin : MachineState) {w : Nat} (td : BitVec w) : Prop :=
  (∀ g j, g<65536 → j<32 → readBuffer origin (pairOffset g j) 64=serializedPair td (32*g+j)) ∧
  (∀ g j, g<65536 → j<2 → readBuffer origin (8*bridgeWord g j) 32=bridgeVal td g j) ∧
  (∀ g j k, g<65536 → (j=2 ∨ j=4 ∨ j=6) → k<2 →
    readBuffer origin (8*cacheWord g j+32*k) 32=cachedVal td g j k)

def slot (k : Nat) := 16+4*k
def source (g : Nat) (a : Job) := if a.h=0 then pairWord g a.j else
  if Cached a.large a.h a.j then cacheWord g a.j else slot a.src
def target (g : Nat) (a : Job) := if a.dst=0 then treeWord (node g a.h a.j) else slot a.dst

theorem range_node {g h j : Nat} (hg : g<65536) (hh : h<5) (hj : j<width h) :
    131072≤node g h j ∧ node g h j<4194304 := by
  interval_cases h <;> simp [node,width] at hj ⊢ <;> omega

theorem jsmall {m p a} (ok : Good m p a) : a.j<32 := lt_of_lt_of_le ok.2.1 (Nat.div_le_self ..)

structure Pinned (g : Nat) (s : MachineState) : Prop where
  groupReg : s.getReg .x7=BitVec.ofNat 64 (256*g)
  cacheBase : s.getReg .x2=BitVec.ofNat 64 (center (g%2)) + BitVec.ofNat 64 (32*g)
  innerStep : s.getReg .x24=5242880
  outerStep : s.getReg .x22=145227776
  pivot : s.getReg .x29=wordAddress (pairWord g 15)
  mode : s.getReg .x5=0
  size : s.getReg .x11=64
  kind : s.getReg .x13=0
  bases : ∀ h, h<5 → s.getReg (baseReg h)=wordAddress (treeWord (node 0 h 0))
  strides : ∀ i, i≤8 → s.getReg (strideReg i)=BitVec.ofNat 64 (4096*i)

structure Ready (g : Nat) (p : Job) (s : MachineState) extends Pinned g s : Prop where
  prevSrc : p.h=0 → s.getReg .x10=wordAddress (pairWord g p.j)
  prevDst : ¬takeBank p → p.dst≠0 → s.getReg .x12=wordAddress (slot p.dst)

theorem Pinned.keep {g s t} (b : Pinned g s) (r : ∀ q, Reg.x10≠q → Reg.x12≠q → t.getReg q=s.getReg q) : Pinned g t := by
  refine ⟨(r _ (by decide) (by decide)).trans b.groupReg,(r _ (by decide) (by decide)).trans b.cacheBase,
    (r _ (by decide) (by decide)).trans b.innerStep,(r _ (by decide) (by decide)).trans b.outerStep,
    (r _ (by decide) (by decide)).trans b.pivot,
    (r _ (by decide) (by decide)).trans b.mode,(r _ (by decide) (by decide)).trans b.size,
    (r _ (by decide) (by decide)).trans b.kind,?_,?_⟩
  · intro h e; exact (r _ (by interval_cases h <;> decide) (by interval_cases h <;> decide)).trans (b.bases h e)
  · intro i e; exact (r _ (by interval_cases i <;> decide) (by interval_cases i <;> decide)).trans (b.strides i e)

private theorem pair_sel {g s} (b : Pinned g s) (k : Nat) (hk : k<16) :
    (seq s [selectPair k]).getReg .x10=wordAddress (pairWord g (2*k+1)) := by
  unfold selectPair;split
  · change s.getReg .x29-s.getReg (strideReg (7-k))=_
    rw [b.pivot,b.strides _ (by omega)]
    rw [BitVec.sub_eq_iff_eq_add]
    unfold wordAddress pairWord;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  · change s.getReg .x29+s.getReg (strideReg (k-7))=_
    rw [b.pivot,b.strides _ (by omega)]
    unfold wordAddress pairWord;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega

private theorem pair_back {g j : Nat} (s : MachineState) (r : s.getReg .x10=wordAddress (pairWord g (j+1))) :
    (seq s [.addi .x10 .x10 2048]).getReg .x10=wordAddress (pairWord g j) := by
  change s.getReg .x10+signExtend12 2048=_
  rw [r,show signExtend12 2048= -(BitVec.ofNat 64 2048) by decide,←BitVec.sub_eq_add_neg]
  rw [BitVec.sub_eq_iff_eq_add]
  unfold wordAddress pairWord;rw [←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega

private theorem slot_imm (i : Nat) (hi : i≤6) :
    signExtend12 (BitVec.ofNat 12 (128+32*i))=wordAddress (slot i) := by interval_cases i <;> decide

theorem bridge_addr {g s} (b : Pinned g s) (j : Nat) :
    s.getReg .x2+BitVec.ofNat 64 (32*j)=wordAddress (bridgeWord g j) := by
  rw [b.cacheBase,wordAddress,←BitVec.ofNat_add,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64); unfold bridgeWord bridgeIndex Slots.bridge center treeWord;omega

private theorem cache_addr {g s} (b : Pinned g s) (hg : g<65536) (j : Nat) (hj : j=2 ∨ j=4 ∨ j=6) :
    (seq s (cacheOps (g%2) j)).getReg .x10=wordAddress (cacheWord g j) := by
  rcases hj with rfl|rfl|rfl
  · change s.getReg .x2+s.getReg .x22=_
    rw [b.cacheBase,b.outerStep,show (145227776:Word)=BitVec.ofNat 64 145227776 from rfl]
    rw [wordAddress,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); dsimp [cacheWord,cacheIndex,treeWord,center,Slots.stripe];omega
  · change s.getReg .x2-s.getReg .x24=_
    rw [b.cacheBase,b.innerStep,show (5242880:Word)=BitVec.ofNat 64 5242880 from rfl,
      BitVec.sub_eq_iff_eq_add,wordAddress,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); dsimp [cacheWord,cacheIndex,treeWord,center,Slots.stripe];omega
  · change s.getReg .x2+s.getReg .x24=_
    rw [b.cacheBase,b.innerStep,show (5242880:Word)=BitVec.ofNat 64 5242880 from rfl]
    rw [wordAddress,←BitVec.ofNat_add,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); dsimp [cacheWord,cacheIndex,treeWord,center,Slots.stripe];omega

private theorem src_good {g s m p a} (run : ¬takeBank a) (b : Ready g p s) (hg : g<65536) (ok : Good m p a) :
    (seq s (srcOps (g%2) a)).getReg .x10=wordAddress (source g a) := by
  have j:=jsmall ok
  unfold srcOps source
  by_cases h : a.h=0
  · rw [if_pos h,if_pos h]
    have base:=pair_sel b.toPinned (a.j/2) (by omega)
    by_cases even : a.j%2=0
    · rw [if_pos even]
      rw [show 2*(a.j/2)+1=a.j+1 by omega] at base
      split
      · exact pair_back _ base
      · rename_i other
        have ⟨prev,e⟩:=ok.2.2.2.1 h even (by tauto)
        exact pair_back s (e ▸ b.prevSrc prev)
    · rw [if_neg even,if_pos (Or.inl (by omega)),List.append_nil]
      rwa [show 2*(a.j/2)+1=a.j by omega] at base
  · rw [if_neg h,if_neg h,if_neg run]
    by_cases hit : Cached a.large a.h a.j
    · rw [if_pos hit,if_pos hit];exact cache_addr b.toPinned hg _ hit.2.2
    rw [if_neg hit,if_neg hit]
    change 0#64+signExtend12 (BitVec.ofNat 12 (128+32*a.src))=_
    rw [BitVec.zero_add,slot_imm _ (le_of_lt (ok.2.2.2.2.2 h run hit).2.1)]

theorem root_base {g s} (b : Pinned g s) (hg : g<65536) (h : Nat) (hh : h<5) :
    (seq s (ReplayRow.rootOps h)).getReg .x12=wordAddress (treeWord (node g h 0)) := by
  have base:=b.bases h hh
  interval_cases h <;>
    simp only [seq,ReplayRow.rootOps,List.foldl_cons,List.foldl_nil,Straight.step,Cmd.instr,execInstrBr,
      MachineState.getReg_setPC,Opening.getReg_setReg,baseReg] at base ⊢ <;>
    simp (config := {decide := true}) only [base,b.groupReg,ite_true,ite_false,ne_eq,not_false_eq_true,true_and,false_and] <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp [wordAddress,node,width,treeWord,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : 256*g<2^64)] <;> omega

private theorem dst_good {g s m p a} (b : Pinned g s) (notBank : ¬takeBank a ∨ a.dst=0)
    (prevDst : ¬takeBank p → a.dst=p.dst → p.dst≠0 → s.getReg .x12=wordAddress (slot p.dst)) (hg : g<65536) (ok : Good m p a) :
    (seq s (dstOps p a)).getReg .x12=wordAddress (target g a) := by
  unfold dstOps target
  by_cases d : a.dst=0
  · rw [if_pos d,if_pos d]
    have root:=root_base b hg a.h ok.1
    split
    · rename_i el;rw [List.append_nil,root,el.2]
    · have off : signExtend12 (BitVec.ofNat 12 (32*a.j))=BitVec.ofNat 64 (32*a.j) :=
        (show ∀ j : Fin 32, signExtend12 (BitVec.ofNat 12 (32*j.val))=BitVec.ofNat 64 (32*j.val) by decide +kernel) ⟨_,jsmall ok⟩
      rw [seq,List.foldl_append]
      change (seq s (ReplayRow.rootOps a.h)).getReg .x12+signExtend12 (BitVec.ofNat 12 (32*a.j))=_
      rw [root,off,wordAddress,wordAddress,←BitVec.ofNat_add];unfold treeWord node;apply congrArg (BitVec.ofNat 64);omega
  · have nb : ¬takeBank a := by rcases notBank with h|h; exact h; exact absurd h d
    rw [if_neg d,if_neg d,if_neg nb];split
    · rename_i same;rw [same.2];exact prevDst same.1 same.2 (by omega)
    · change 0#64+signExtend12 (BitVec.ofNat 12 (128+32*a.dst))=_
      rw [BitVec.zero_add,slot_imm _ ok.2.2.1]

private theorem src_dest (par : Nat) (a : Job) (c : Cmd) (h : c∈srcOps par a) :
    dest c=some .x10 ∨ (dest c=some .x12 ∧ Cached a.large a.h a.j) := by
  unfold srcOps at h
  by_cases z : a.h=0
  · rw [if_pos z] at h;left;unfold selectPair at h
    split_ifs at h <;> simp at h <;> first | (subst c;rfl) | (rcases h with rfl|rfl <;> rfl)
  rw [if_neg z] at h;left;unfold cacheOps at h
  split_ifs at h <;> first | (split at h <;> simp at h <;> first | (subst c;rfl) | (rcases h with rfl|rfl <;> rfl)) | (simp at h <;> subst c <;> rfl)

private theorem dst_dest (p a : Job) (c : Cmd) (h : c∈dstOps p a) : dest c=some .x12 := by
  have main (n : Nat) (h : c∈ReplayRow.rootOps n) : dest c=some .x12 := by
    unfold ReplayRow.rootOps at h;split at h <;> simp at h <;> first | (subst c;rfl) | (rcases h with rfl|rfl <;> rfl)
  unfold dstOps at h;split_ifs at h <;> simp at h <;> first | exact main _ h | (subst c;rfl) | (rcases h with h|rfl; exact main _ h;rfl)

theorem setup_keeps (par : Nat) (s : MachineState) (p a : Job) (q : Reg) (n : Reg.x10≠q) (d : Reg.x12≠q) :
    (seq s (setup par p a)).getReg q=s.getReg q := by
  apply Straight.keep;intro c hc;rcases List.mem_append.mp hc with e|e
  · rcases src_dest _ _ _ e with eq|⟨eq,_⟩ <;> simp [eq,n,d]
  · simp [dst_dest _ _ _ e,d]

theorem setup_mem (par : Nat) (s : MachineState) (p a : Job) : (seq s (setup par p a)).mem=s.mem := by
  apply noStore;intro r j h;rcases List.mem_append.mp h with e|e
  · rcases src_dest _ _ _ e with eq|⟨eq,_⟩ <;> cases eq
  · have := dst_dest _ _ _ e;cases this

theorem setup_target {g s m p a} (b : Ready g p s) (notBank : ¬takeBank a ∨ a.dst=0) (hg : g<65536) (ok : Good m p a) :
    (seq s (setup (g%2) p a)).getReg .x12=wordAddress (target g a) := by
  let t:=seq s (srcOps (g%2) a)
  have pb:=b.toPinned.keep (t:=t) (by
    intro q n d;apply Straight.keep;intro c hc
    rcases src_dest _ _ _ hc with eq|⟨eq,_⟩ <;> simp [eq,n,d])
  have eq : seq s (setup (g%2) p a)=seq t (dstOps p a) := List.foldl_append
  · rw [eq];apply dst_good pb notBank _ hg ok
    intro nb same d;apply Eq.trans _ (b.prevDst nb d)
    apply Straight.keep;intro c hc
    rcases src_dest _ _ _ hc with e|⟨_,hit⟩
    · simp [e]
    · have := ok.2.2.2.2.1 hit;omega
theorem inputs {g s m p a} (run : ¬takeBank a) (b : Ready g p s) (hg : g<65536) (ok : Good m p a) :
    Hash.Inputs (seq s (setup (g%2) p a)) (source g a) (target g a) := by
  let t:=seq s (srcOps (g%2) a)
  have eq : seq s (setup (g%2) p a)=seq t (dstOps p a) := List.foldl_append
  have f:=b.toPinned.keep (setup_keeps (g%2) s p a)
  have src : (seq s (setup (g%2) p a)).getReg .x10=wordAddress (source g a) := by
    rw [eq,Straight.keep t _ _ (fun c h => by simp [dst_dest _ _ _ h])];exact src_good run b hg ok
  refine ⟨src,setup_target b (Or.inl run) hg ok,?_,?_,f.mode,f.size,f.kind⟩
  · have j:=jsmall ok;unfold source;split
    · unfold pairWord;omega
    · rename_i hn;split
      · unfold cacheWord cacheIndex Slots.stripe treeWord;omega
      · rename_i no;have := (ok.2.2.2.2.2 hn run no).2.1;unfold slot;omega
  · have n:=range_node hg ok.1 ok.2.1;have := ok.2.2.1;unfold target;split <;> simp only [treeWord,slot] <;> omega

end CommitGolfCandidate.W64.ReplayStep
