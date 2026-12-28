import CommitGolfCandidate.S5CapLayout
import CommitGolfCandidate.S5SlotLoop
set_option Elab.async false
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
def slotValue (x : CheckInput) (q : Fin 4) (j : Nat) :=(S16.VerifyAuth.asView (view true x)).slot j
def pairValue (H : Compression) (a b : Option Late.Digest) (v : Late.Digest) : Late.Digest :=
  if a.isNone && b.isNone then v else H (S16.join (a.getD v) (b.getD v) 0)
theorem pair_model (H : Compression) (x : CheckInput) (q : Fin 4) (j : Nat) :
    pairValue H (lookup H x 128 (2*j)) (lookup H x 128 (2*j+1)) (slotValue x q j)=S16.Auth.batchCap H (S16.VerifyAuth.asView (view true x)) j := by
  unfold S16.Auth.batchCap S16.Auth.pairAt
  rw [lookup_all,lookup_all];rfl

structure Evidence (H : Compression) (x : CheckInput) (q : Fin 4) (s : MachineState) : Prop where
  mark : ∀ j<360,Open.byteAt s (marksBuf+j)=markBit (lookup H x 128 j)
  computed : ∀ j<360,∀ v,lookup H x 128 j=some v → readBuffer s (bucketAddress j) 32=v
  slot : ∀ j<180,readBuffer s (slotAddr j) 32=slotValue x q j
  root : readBuffer s rootBase 32=x.commitment
theorem Evidence.same {H x q s t} (old : Evidence H x q s) (mem : t.mem=s.mem) : Evidence H x q t :=
  ⟨fun j h=>(Open.byte_mem mem _).trans (old.mark j h),fun j h v e=>(read_buffer_memory_congr t s mem _ _).trans (old.computed j h v e),
    fun j h=>(read_buffer_memory_congr t s mem _ _).trans (old.slot j h),(read_buffer_memory_congr t s mem _ _).trans old.root⟩

theorem ChainOutside.byte {s t dst} (changed : ChainOutside s t dst) (a : Nat) (fit : a<MEMORY_BYTES)
    (scratch : a<rowBuf ∨ rowBuf+352≤a) (sep : a<dst ∨ dst+32≤a) (da : dst%8=0) : Open.byteAt t a=Open.byteAt s a := by
  have al : rowBuf%8=0:=by decide
  rw [Open.byte_word,Open.byte_word s,changed _ (by omega) (by omega) (by omega) (by omega)]
theorem Evidence.after_node {H x q s t dst} (old : Evidence H x q s) (frame : ChainOutside s t dst)
    (lo : capBase≤dst) (end_ : dst+32≤saltBuf) (al : dst%8=0) : Evidence H x q t := by
  constructor
  · intro j small
    apply (frame.byte _ (by dsimp [marksBuf,MEMORY_BYTES];omega) (Or.inr (by dsimp [rowBuf,marksBuf];omega))
      (Or.inl (by dsimp [marksBuf];unfold capBase at lo;omega)) al).trans (old.mark j small)
  · intro j small v e
    apply (frame.read (bucketAddress j) 32 (by dsimp [bucketAddress,compBase,MEMORY_BYTES];omega)
      (Or.inr (by dsimp [bucketAddress,compBase,rowBuf];omega)) (Or.inl (by dsimp [bucketAddress,compBase];unfold capBase at lo;omega)) al).trans (old.computed j small v e)
  · intro j small;apply (frame.read (slotAddr j) 32 (by dsimp [slotAddr,slotBase,MEMORY_BYTES];omega)
      (Or.inr (by dsimp [slotAddr,slotBase,rowBuf];omega)) (Or.inl (by dsimp [slotAddr,slotBase];unfold capBase at lo;omega)) al).trans (old.slot j small)
  · apply (frame.read rootBase 32 (by decide) (Or.inr (by decide)) (Or.inr (end_.trans (by decide))) al).trans old.root

def capVal (H : Compression) (x : CheckInput) (q : Fin 4) (d j : Nat) :=S16.Auth.upper H (S16.Auth.batchCap H (S16.VerifyAuth.asView (view true x))) d j
def progress (H : Compression) (x : CheckInput) (d p : Nat) : Values := fun h i=>
  if h<d ∨ h=d ∧ i<p then capVal H x 0 h i else 0
theorem write_progress (H : Compression) (x : CheckInput) (d p : Nat) :
    replaceNode (progress H x d p) d p (capVal H x 0 d p)=progress H x d (p+1):=by
  funext h j
  by_cases same : h=d
  · subst h;by_cases eq : j=p
    · subst j;simp [replaceNode,progress]
    · have before : j<p ↔ j<p+1:=by omega
      simp [replaceNode,progress,eq,before]
  · simp [replaceNode,progress,same]
theorem advance_progress (H : Compression) (x : CheckInput) (d : Nat) :
    progress H x d (layerCount d)=progress H x (d+1) 0 := by
  funext h j;unfold progress
  by_cases before : h<d
  · simp [before,show h<d+1 by omega]
  by_cases same : h=d
  · subst h;by_cases exists_ : j<layerCount d
    · simp [exists_]
    · simp only [Nat.lt_irrefl,exists_,and_false,or_false,ite_false,Nat.lt_succ_self,true_or,ite_true]
      unfold capVal;cases d
      · change 0=(if j<180 then _ else 0);rw [if_neg (show ¬j<180 from exists_)]
      · rename_i k
        rw [S16.Auth.upper];exact (if_neg (show ¬j<S16.width (14+k) by simpa only [layerCount,show 13+(k+1)=14+k by omega] using exists_)).symm
  · have beyond : ¬h<d+1:=by omega
    simp [before,same,beyond]
end CommitGolfCandidate.S5Machine.Check
