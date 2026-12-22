import CommitGolfCandidate.C20A.Layer
import CommitGolfCandidate.C20A.Chain

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put

theorem childAddr {n i : Nat} (hn : n ≤ 131072) (hi : i < n) (j : Nat) (hj : j ≤ 64) :
    (childF n j).val 0 i = nodeAt (2*(n+i)) + j := by
  simp only [childF,F.val,F.raw,nodeAt,modulus];omega
theorem highAddr {n i : Nat} (hn : n ≤ 131072) (hi : i < n) (j : Nat) (hj : j ≤ 32) :
    (highF n j).val 0 i = nodeAt (n+i)+j := by
  simp only [highF,F.val,F.raw,nodeAt,modulus];omega
theorem maskSmall {w : Nat} (hw : w ≤ 240) : 2^(w-192)-1 < modulus := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-192 ≤ 48 by omega)
  unfold modulus;omega

def saveTop (b : Ctx) (m : Mem) (x y w : Nat) :=
  truncTop (hashAt b m x y) y w

theorem produce {m z : Mem} {x j w : Nat} {v : Dg} (b : Ctx)
    (lo : 192 ≤ w) (hi : w ≤ 240) (f : Frame m z 0 32)
    (value : keepLow w (b.o.compression (rd z x 512)) = v) :
    Produced m (saveTop b z x (nodeAt j) w) j v := by
  subst v
  exact ⟨cutTop lo (hashRead b z x (nodeAt j)),cleanKeep _ hi,
    m,z,Or.inl rfl,f,(hashFrame b z x (nodeAt j)).chain (highCutFrame _ _ _)⟩

theorem produceT {m z0 z : Mem} {x j w : Nat} {v : Dg} (b : Ctx)
    (lo : 192 ≤ w) (hi : w ≤ 240) (tc : TagC (2*j+1))
    (f0 : Frame m z0 (nodeAt (2*j+1)+30) (nodeAt (2*j+1)+32)) (f : Frame z0 z 0 32)
    (value : keepLow w (b.o.compression (rd z x 512)) = v) :
    Produced m (saveTop b z x (nodeAt j) w) j v := by
  subst v
  exact ⟨cutTop lo (hashRead b z x (nodeAt j)),cleanKeep _ hi,
    z0,z,Or.inr ⟨tc,f0⟩,f,(hashFrame b z x (nodeAt j)).chain (highCutFrame _ _ _)⟩

theorem softMap {n i : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n) (range : n+i < 256 ∨ 65536 ≤ n+i)
    (value : tree (n+i) = keepLow 238 (pairHash b tree (n+i))) :
    Maps b 0 i (softOps n) (Layer b msg tree n 0 i) (Layer b msg tree n 0 (i+1)) := by
  intro d p
  obtain ⟨l,r,_⟩ := p.kidsExact bound hi (by unfold TagC;omega)
  have v := softHash b tree d.m (n+i) _ l r
  have e : (play b 0 i d (softOps n)).m = saveTop b d.m (nodeAt (2*(n+i))) (nodeAt (n+i)) 238 := by
    simp only [softOps,cutOps,play,List.foldl_cons,List.foldl_nil,tick,
      childAddr bound hi 0 (by decide),highAddr bound hi 0 (by decide),highAddr bound hi 24 (by decide),
      val_con (maskSmall (w:=238) (by decide)),add_zero]
    rfl
  rw [e]
  exact p.update bound hi (produce b (w := 238) (x:=nodeAt (2*(n+i))) (by decide) (by decide)
    (fun _ _ => rfl) (by rw [v,←value]))

theorem wideMap {n i : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n) (range : 65536 ≤ n+i)
    (value : tree (n+i) = keepLow 240 (pairHash b tree (n+i))) :
    Maps b 0 i (wideOps n) (Layer b msg tree n 0 i) (Layer b msg tree n 0 (i+1)) := by
  intro d p
  obtain ⟨l,r,_⟩ := p.kidsExact bound hi (by unfold TagC;omega)
  have v := softHash b tree d.m (n+i) _ l r
  have e : (play b 0 i d (wideOps n)).m =
      put (hashAt b d.m (nodeAt (2*(n+i))) (nodeAt (n+i))) (nodeAt (n+i)+30) (0 : BitVec 16) := by
    simp only [wideOps,play,List.foldl_cons,List.foldl_nil,tick,
      childAddr bound hi 0 (by decide),highAddr bound hi 0 (by decide),highAddr bound hi 30 (by decide),
      val_con (n:=0) (by decide),add_zero]
    rfl
  rw [e]
  apply p.update bound hi
  refine ⟨?_,?_,d.m,d.m,Or.inl rfl,fun _ _ => rfl,
    (hashFrame b d.m (nodeAt (2*(n+i))) (nodeAt (n+i))).chain (Frame.write (by omega) (by omega))⟩
  · rw [cut240 (hashRead b d.m (nodeAt (2*(n+i))) (nodeAt (n+i))),v,←value]
  · rw [value]; exact cleanKeep _ le_rfl

theorem hardEval {n i h k w : Nat} (b : Ctx) (d : Data) (bound : n ≤ 131072) (hi : i < n)
    (hh : h ≤ 16) (hw : w ≤ 240) :
    let e := play b 0 i d (hardOps n h k w)
    let z := hardMid b i d (nodeAt (2*(n+i))) h k
    e.q = z.q ∧ e.m = saveTop b z.m 0 (nodeAt (n+i)) w := by
  simp only [hardOps,List.foldl_append,cutOps,play,List.foldl_cons,List.foldl_nil,tick,
    childAddr bound hi 0 (by decide),childAddr bound hi 62 (by decide),
    highAddr bound hi 0 (by decide),highAddr bound hi 24 (by decide),
    val_con (maskSmall hw),val_con (n:=h+1) (by unfold modulus;omega),
    val_con (n:=0) (by decide),add_zero]
  exact ⟨rfl,rfl⟩

theorem hardMap {n i h k w : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n) (h1 : 0 < h) (hh : h ≤ 16) (hk : 2 ≤ k)
    (lo : 192 ≤ w) (hw : w ≤ 240) (range : 256 ≤ n+i ∧ n+i < 65536)
    (value : tree (n+i) = hardValue b tree h k w (n+i)) :
    Maps b 0 i (hardOps n h k w) (Layer b msg tree n h i) (Layer b msg tree n h (i+1)) := by
  intro d p
  obtain ⟨l,r⟩ := p.kids bound hi
  have tag := splitAt _ _ _ _ _ (by decide) (p.tag (by omega)) p.below.pad
  obtain ⟨q,f0,f,key⟩ := midSpec b i d _ h k (by unfold nodeAt;omega) hk l r tag
  obtain ⟨eq,em⟩ := hardEval (k:=k) b d bound hi hh hw
  rw [eq,q,em]
  apply p.update bound hi
  have f0' : Frame d.m (tagged d.m (nodeAt (2*(n+i))) h)
      (nodeAt (2*(n+i)+1)+30) (nodeAt (2*(n+i)+1)+32) := by
    rw [show nodeAt (2*(n+i)+1)+30 = nodeAt (2*(n+i))+62 by unfold nodeAt;omega,
      show nodeAt (2*(n+i)+1)+32 = nodeAt (2*(n+i))+64 by unfold nodeAt;omega]
    exact f0
  apply produceT b lo hw (by unfold TagC;omega) f0' f
  rw [key,value];rfl

end C20A
