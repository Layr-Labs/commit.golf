import CommitGolfCandidate.C20A.Layer
import CommitGolfCandidate.C20A.Chain

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put

theorem childAddr {n i : Nat} (hn : n ≤ 131072) (hi : i < n) (small : n+i < 131072)
    (j : Nat) (hj : j ≤ 64) :
    (childF n j).val 0 i = nodeAt (2*(n+i)) + j := by
  simp only [childF,F.val,F.raw,nodeAt,modulus];omega
/-- The children of height-7 node `131072+i` are the two adjacent height-6 roots of block `i`. -/
theorem child7Addr {i : Nat} (hi : i < 131072) (j : Nat) (hj : j ≤ 64) :
    (child7F j).val 0 i = nodeAt (2*(131072+i)) + j := by
  simp only [child7F,F.val,F.raw,nodeAt,modulus];omega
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
    (f0 : Frame m z0 (nodeAt (2*j+1)+22) (nodeAt (2*j+1)+24)) (f : Frame z0 z 0 32)
    (value : keepLow w (b.o.compression (rd z x 512)) = v) :
    Produced m (saveTop b z x (nodeAt j) w) j v := by
  subst v
  exact ⟨cutTop lo (hashRead b z x (nodeAt j)),cleanKeep _ hi,
    z0,z,Or.inr ⟨tc,f0⟩,f,(hashFrame b z x (nodeAt j)).chain (highCutFrame _ _ _)⟩

theorem softMap {n i : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n) (small : n+i < 131072) (range : n+i < 256)
    (value : tree (n+i) = keepLow 238 (pairHash b tree (n+i))) :
    Maps b 0 i (softOps n) (Layer b msg tree n 0 i) (Layer b msg tree n 0 (i+1)) := by
  intro d p
  obtain ⟨l,r,_⟩ := p.kidsExact bound hi (by omega) (by unfold TagC;omega)
  have v := softHash b tree d.m (n+i) _ l r
  have e : (play b 0 i d (softOps n)).m = saveTop b d.m (nodeAt (2*(n+i))) (nodeAt (n+i)) 238 := by
    simp only [softOps,cutOps,play,List.foldl_cons,List.foldl_nil,tick,
      childAddr bound hi small 0 (by decide),highAddr bound hi 0 (by decide),highAddr bound hi 16 (by decide),
      val_con (maskSmall (w:=238) (by decide)),add_zero]
    rfl
  rw [e]
  exact p.update bound hi (produce b (w := 238) (x:=nodeAt (2*(n+i))) (by decide) (by decide)
    (fun _ _ => rfl) (by rw [v,←value]))

theorem softMap7 {i : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree) (hi : i < 131072)
    (value : tree (131072+i) = keepLow 238 (pairHash b tree (131072+i))) :
    Maps b 0 i soft7Ops (Layer b msg tree 131072 0 i) (Layer b msg tree 131072 0 (i+1)) := by
  intro d p
  obtain ⟨l,r,_⟩ := p.kidsExact le_rfl hi (by omega) (by unfold TagC;omega)
  have v := softHash b tree d.m (131072+i) _ l r
  have e : (play b 0 i d soft7Ops).m =
      saveTop b d.m (nodeAt (2*(131072+i))) (nodeAt (131072+i)) 238 := by
    simp only [soft7Ops,cutOps,play,List.foldl_cons,List.foldl_nil,tick,
      child7Addr hi 0 (by decide),highAddr le_rfl hi 0 (by decide),highAddr le_rfl hi 16 (by decide),
      val_con (maskSmall (w:=238) (by decide)),add_zero]
    rfl
  rw [e]
  exact p.update le_rfl hi (produce b (w := 238) (x:=nodeAt (2*(131072+i))) (by decide) (by decide)
    (fun _ _ => rfl) (by rw [v,←value]))

theorem hardEval {n i h k w : Nat} (b : Ctx) (d : Data) (bound : n ≤ 131072) (hi : i < n)
    (small : n+i < 131072) (hh : h ≤ 16) (hw : w ≤ 240) :
    let e := play b 0 i d (hardOps n h k w)
    let z := hardMid b i d (nodeAt (2*(n+i))) h k
    e.q = z.q ∧ e.m = saveTop b z.m 0 (nodeAt (n+i)) w := by
  simp only [hardOps,List.foldl_append,cutOps,play,List.foldl_cons,List.foldl_nil,tick,
    childAddr bound hi small 0 (by decide),childAddr bound hi small 54 (by decide),
    highAddr bound hi 0 (by decide),highAddr bound hi 16 (by decide),
    val_con (maskSmall hw),val_con (n:=h+1) (by unfold modulus;omega),
    val_con (n:=0) (by decide),add_zero]
  exact ⟨rfl,rfl⟩

theorem swapW23_tagPad (tag : BitVec 16) :
    ((0 : BitVec 64) ++ (tag ++ (0 : BitVec 176)) : Dg) =
      GradedParent.C2.T.swapW23 (tag ++ (0 : BitVec 240)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [GradedParent.C2.T.swapW23_getLsbD _ j hj]
  simp only [BitVec.getLsbD_append]
  by_cases h1 : j < 128
  · simp [h1, show j < 176 by omega, show j < 192 by omega, show j < 240 by omega]
  · by_cases h2 : j < 176
    · simp [h1, h2, show j < 192 by omega, show j + 64 < 240 by omega]
    · by_cases h3 : j < 192
      · simp [h1, h2, h3, show ¬(j + 64 < 240) by omega, show j + 64 - 240 = j - 176 by omega]
      · simp [h1, h2, h3, show j - 64 < 240 by omega]

theorem hardMap {n i h k w : Nat} (b : Ctx) (msg : MessageAt) (tree : Tree)
    (bound : n ≤ 131072) (hi : i < n) (h1 : 0 < h) (hh : h ≤ 16) (hk : 2 ≤ k)
    (lo : 192 ≤ w) (hw : w ≤ 240) (range : 256 ≤ n+i ∧ n+i < 65536)
    (value : tree (n+i) = hardValue b tree h k w (n+i)) :
    Maps b 0 i (hardOps n h k w) (Layer b msg tree n h i) (Layer b msg tree n h (i+1)) := by
  intro d p
  obtain ⟨l,rLo,rHi⟩ := p.kids bound hi (by omega)
  have tagRaw := splitAt _ _ _ _ _ (by decide) p.below.pad.2
    (splitAt _ _ _ _ _ (by decide) (p.tag (by omega)) p.below.pad.1)
  have tag : rd d.m 32 256 = GradedParent.C2.T.swapW23 (BitVec.ofNat 16 (h+257) ++ (0 : BitVec 240)) :=
    tagRaw.trans (swapW23_tagPad _)
  obtain ⟨q,f0,f,key⟩ := midSpec b i d _ h k (by unfold nodeAt;omega) hk l rLo rHi tag
  obtain ⟨eq,em⟩ := hardEval (k:=k) b d bound hi (by omega) hh hw
  rw [eq,q,em]
  apply p.update bound hi
  have f0' : Frame d.m (tagged d.m (nodeAt (2*(n+i))) h)
      (nodeAt (2*(n+i)+1)+22) (nodeAt (2*(n+i)+1)+24) := by
    rw [show nodeAt (2*(n+i)+1)+22 = nodeAt (2*(n+i))+54 by unfold nodeAt;omega,
      show nodeAt (2*(n+i)+1)+24 = nodeAt (2*(n+i))+56 by unfold nodeAt;omega]
    exact f0
  apply produceT b lo hw (by unfold TagC;omega) f0' f
  rw [key,value];rfl

end C20A
