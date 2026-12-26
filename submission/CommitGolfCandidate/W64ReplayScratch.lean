import CommitGolfCandidate.W64ReplayMeaning

/-! The six scratch cells are disjoint from both the ABI and the writer's
observable words. Only completed sibling subtrees update the virtual heap. -/
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def place (g : Nat) (a : Job) (v : BitVec 256) (heap : Heap) : Heap :=
  fun i => if a.dst=0 ∧ i=node g a.h a.j then v else heap i

theorem written {g p a s m} (hg : g<65536) (b : Ready g p s) (ok : Good m p a) (y : BitVec 256) :
    (after g p a s y).mem=(writeBits s (wordAddress (target g a)) (saved a.h y)).mem := by
  have r:=inputs b hg ok
  have update : (after g p a s y).mem=(writeBits (Straight.seq s (setup p a)) (wordAddress (target g a)) (saved a.h y)).mem := by
    unfold after raw saved;split
    · rfl
    · exact Hash.masked_memory _ _ _ r.target r.dstRange
  rw [update]
  exact write_bits_memory_congr _ _ _ _ (setup_mem ..)

private theorem read_here (s : MachineState) (n : Nat) (y : BitVec 256) :
    readBuffer (writeBits s (wordAddress n) y) (8*n) 32=y := by
  simpa only [wordAddress,Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] using
    write_bits_digest (bits:=256) s (8*n) 0 y (by decide) (by decide)

theorem store {g p a s m origin heap} (hg : g<65536) (b : Ready g p s) (ok : Good m p a) (y : BitVec 256)
    (old : MemoryAt origin s heap) : MemoryAt origin (after g p a s y) (place g a (saved a.h y) heap) := by
  have nb:=range_node hg ok.1 ok.2.1
  have sm:=ok.2.2.1
  have upd:=written hg b ok y
  have cap : 8*target g a+32≤2^64 := by unfold target;split <;> simp only [treeWord,slot] <;> omega
  constructor
  · intro i hi;unfold nodeDigest place;rw [read_buffer_memory_congr _ _ upd]
    split
    · rename_i eq;rw [target,if_pos eq.1,eq.2];exact read_here ..
    · rename_i ne;apply Eq.trans _ (old.nodes i hi)
      apply write_bits_read_outside _ _ _ _ _ cap (by unfold treeWord;omega)
      unfold target;split <;> simp only [treeWord,slot] <;> omega
  · intro x len room sep low;rw [read_buffer_memory_congr _ _ upd]
    apply Eq.trans _ (old.outside x len room sep low)
    apply write_bits_read_outside _ _ _ _ _ cap room
    unfold target;unfold treeWord at sep;split <;> simp only [treeWord,slot] <;> omega

theorem roll_frame {g p s m t origin heap} {xs : List Job} (hg : g<65536) (b : Ready g p s) (ok : valid m p xs=true)
    (old : MemoryAt origin s heap) (hit : t∈support (roll g p xs s)) : ∃ u, MemoryAt origin t u := by
  induction xs generalizing p s m heap with
  | nil => simp only [roll,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨_,old⟩
  | cons a xs ih =>
    rw [roll,mem_support_bind_iff] at hit;obtain ⟨u,h,tail⟩:=hit;obtain ⟨y,rfl⟩:=cell_hit h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih (after_ready hg b ok.1 y) ok.2 (store hg b ok.1 y old) tail

section
variable {w : Nat} (o : Oracle) (td : BitVec w) (g : Nat)

/-- Independent of the original heap, even for an arbitrary trapdoor. -/
def value : Nat → Nat → BitVec 256
  | 0,j => o.compression (serializedPair td (32*g+j))
  | h+1,j => projectReply (o.compression (value h (2*j+1) ++ value h (2*j)))

def landing (heap : Heap) (a : Job) := place g a (value o td g a.h a.j) heap

def install (v : Nat) (heap : Heap) := (plan v).foldl (landing o td g) heap

def Scratch (s : MachineState) (m : Tags) := ∀ k, 1≤k → k≤6 → ∀ h j,
  m k=some (h,j) → readBuffer s (8*slot k) 32=value o td g h j

theorem query_value {p a s m origin heap} (hg : g<65536) (ok : Good m p a) (old : MemoryAt origin s heap)
    (pairs : PairsAt origin td) (sc : Scratch o td g s m) :
    saved a.h (o.compression (ask g a s))=value o td g a.h a.j := by
  unfold ask source saved
  cases e : a.h with
  | zero =>
    have j:=jsmall ok
    have eq: readBuffer s (8*pairWord g a.j) 64=serializedPair td (32*g+a.j) :=
      (old.outside _ 64 (by unfold pairWord;omega) (Or.inr (by unfold pairWord treeWord;omega))
        (Or.inr (by unfold pairWord;omega))).trans (pairs g a.j hg j)
    rw [if_pos rfl,eq,value];rfl
  | succ h =>
    obtain ⟨lo,hi,l,r⟩:=ok.2.2.2.2 (by omega)
    rw [e,Nat.add_sub_cancel] at l r
    rw [if_neg (by omega),read_compression_halves _ _ (by unfold slot;omega),
      show 8*slot a.src+32=8*slot (a.src+1) by unfold slot;omega,sc _ lo (by omega) _ _ l,
      sc (a.src+1) (by omega) (by omega) _ _ r,value];rfl

theorem update_scratch {p a s m} (hg : g<65536) (b : Ready g p s) (ok : Good m p a) (y : BitVec 256)
    (sc : Scratch o td g s m) (eq : saved a.h y=value o td g a.h a.j) : Scratch o td g (after g p a s y) (put m a) := by
  intro k lo hi h j tag
  rw [read_buffer_memory_congr _ _ (written hg b ok y),eq]
  unfold put at tag
  split at tag
  · rename_i same;obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj tag)
    rw [target,if_neg (by omega),same];exact read_here ..
  · apply Eq.trans _ (sc _ lo hi _ _ tag)
    have nb:=range_node hg ok.1 ok.2.1;have sm:=ok.2.2.1
    apply write_bits_read_outside
    · unfold target;split <;> simp only [treeWord,slot] <;> omega
    · unfold slot;omega
    · unfold target;split <;> simp only [treeWord,slot] <;> omega

theorem roll_memory {p s m origin heap} {xs : List Job} (hg : g<65536) (b : Ready g p s) (ok : valid m p xs=true)
    (old : MemoryAt origin s heap) (pairs : PairsAt origin td) (sc : Scratch o td g s m) :
    MemoryAt origin (evaluated o g p xs s) (xs.foldl (landing o td g) heap) := by
  induction xs generalizing p s m heap with
  | nil => exact old
  | cons a xs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have val:=query_value o td g hg ok.1 old pairs sc
    let y:=o.compression (ask g a s)
    have mem:=store hg b ok.1 y old
    rw [show saved a.h y=_ from val] at mem
    exact ih (after_ready hg b ok.1 y) ok.2 mem (update_scratch o td g hg b ok.1 y sc val)
end
end CommitGolfCandidate.W64.ReplayStep
