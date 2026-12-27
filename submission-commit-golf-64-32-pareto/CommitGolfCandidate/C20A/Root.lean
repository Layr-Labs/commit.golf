import CommitGolfCandidate.C20A.Layer
import CommitGolfCandidate.C20A.HighCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
abbrev rootAddr := 4294971392
abbrev heapRoot := 4311744544

def moved (m : Mem) (j : Nat) := put m (rootAddr+j) (rd m (heapRoot+j) 64)

theorem copyOne (b : Ctx) (d : Data) (j : Nat) (h : j ≤ 24) :
    (play b 0 0 d (copyOps j)).m = moved d.m j := by
  simp only [copyOps,play,List.foldl_cons,List.foldl_nil,tick,
    val_con (n:=heapRoot+j) (by unfold heapRoot modulus;omega),
    val_con (n:=rootAddr+j) (by unfold rootAddr modulus;omega)]
  rfl

theorem words (m : Mem) (a : Nat) :
    rd m a 256 = ((rd m (a+24) 64 ++ rd m (a+16) 64) ++ rd m (a+8) 64) ++ rd m a 64 := by
  have e := splitAt m (a+16) (a+24) (rd m (a+24) 64) (rd m (a+16) 64) (by omega) rfl rfl
  have f := splitAt m (a+8) (a+16) _ (rd m (a+8) 64) (by omega) e rfl
  exact splitAt m a (a+8) _ (rd m a 64) (by omega) f rfl

theorem movedWord (m : Mem) (j a : Nat) (ha : a%8 = 0) (hj : j%8 = 0) :
    rd (moved m j) a 64 = if a=rootAddr+j then rd m (heapRoot+j) 64 else rd m a 64 := by
  unfold moved
  split
  · rename_i e;subst a;exact selfRead _ _ _
  · apply far;unfold rootAddr at *;omega

theorem copyWhole (b : Ctx) (d : Data) :
    let e := play b 0 0 d rootOps
    rd e.m rootAddr 256 = rd d.m heapRoot 256 ∧ Frame d.m e.m rootAddr (rootAddr+32) := by
  dsimp only
  rw [rootOps,play_add,play_add,play_add,copyOne _ _ _ (by decide),copyOne _ _ _ (by decide),
    copyOne _ _ _ (by decide),copyOne _ _ _ (by decide)]
  constructor
  · rw [words,words d.m heapRoot]
    simp (disch := decide) only [movedWord,add_zero,↓reduceIte]
    norm_num [rootAddr,heapRoot]
  · exact Frame.more (Frame.more (Frame.more (Frame.write (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

def Final (b : Ctx) (msg : MessageAt) (tree : Tree) : Inv :=
  fun m q => Band b msg tree 1 m q ∧ rd m rootAddr 256 = rd m heapRoot 256

theorem rootMap (b : Ctx) (msg : MessageAt) (tree : Tree) :
    Maps b 0 0 rootOps (Band b msg tree 1) (Final b msg tree) := by
  intro d p
  obtain ⟨r,e⟩ := copyWhole b d
  refine ⟨⟨p.endTape,⟨(e.read (by decide)).trans p.pad.1,(e.read (by decide)).trans p.pad.2⟩,?_,?_,?_⟩,r.trans (e.read (by decide)).symm⟩
  · intro i hi
    exact e.saved (p.saved i hi) (by unfold spanAt rootAddr;omega)
  · intro g hg;exact (p.cache g hg).move e (by unfold cellBase blockAt rootAddr;omega)
  · intro j lo hi keep
    exact (p.heap j lo hi keep).frame e (by unfold nodeAt rootAddr;omega)

end C20A
