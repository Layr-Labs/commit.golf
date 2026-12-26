import CommitGolfCandidate.ReconstructedBindingReplay
import CommitGolfCandidate.TwoPermutationCheckerPaths
import CommitGolfCandidate.ReconstructedYLeaf

namespace CommitGolfCandidate.Reconstruction.Binding
open CommitGolf OracleComp TwoPermutationPrototype.Sampling TwoPermutationPrototype.RV64

theorem history_mono {early late : List PublicRow} (more : early ⊆ late) :
    history early ⊆ history late := by
  rintro ⟨k,v⟩ h
  exact (mem_history _ _ _).2 (more ((mem_history _ _ _).1 h))

theorem Path.mono {early late : History} (more : early ⊆ late)
    {C h dir root leaf} (p : Path early C h dir root leaf) : Path late C h dir root leaf := by
  induction p with
  | root => exact .root _
  | step _ l r side cl cr seen ok ih => exact .step ih l r side cl cr (fun j hj => more (seen j hj)) ok

theorem ReplayWitness.mono {early late : List PublicRow} (more : early ⊆ late)
    (hit : ReplayWitness early) : ReplayWitness late := by
  have keep := history_mono more
  rcases hit with ⟨a,b,v,ne,ha,hb⟩ | ⟨C,d,l,r,l',r',cl,cr,cl',cr',ha,hb,ne,eq⟩ |
    ⟨p,c,i,n,m,x,y,a,b,h,ne⟩
  · exact Or.inl ⟨a,b,v,ne,keep ha,keep hb⟩
  · exact Or.inr (Or.inl ⟨C,d,l,r,l',r',cl,cr,cl',cr',fun j hj => keep (ha j hj),
      fun j hj => keep (hb j hj),ne,eq⟩)
  · exact Or.inr (Or.inr ⟨p,c,i,n,m,x,y,fun row hr => more (a row hr),fun row hr => more (b row hr),h,ne⟩)

def oracleCompression (oracle : Oracle) : Compress :=
  fun k => unpack (oracle.compression (encodeKey k))

def route (index : Index) := (List.range 24).map (fun bit => index.val.testBit bit)

/-- An authenticated Y-leaf opening: the leaf's two compression rows and its permutation row are recorded,
and the recorded path from the leaf digest (low 240 bits of `yReply`) reaches the root. -/
structure Opening (oracle : Oracle) (index : Index) (value : Entry) (root : Commitment)
    (rows : List PublicRow) where
  salt : BitVec 120
  leaf : ∀ row ∈ yRows oracle.permutation oracle.compression index salt value, row ∈ rows
  path : Path (history rows) (oracleCompression oracle) 24 (route index) (unpack root)
    (unpack (leafDigestW 240 (yReply oracle.permutation oracle.compression index salt value)))

theorem opening_conflict (oracle : Oracle) (index : Index) (root : Commitment) (a b : Entry)
    (different : a ≠ b) (rows₀ rows₁ : List PublicRow)
    (l : Opening oracle index a root rows₀) (r : Opening oracle index b root rows₁) :
    ReplayWitness (rows₀ ++ rows₁) := by
  classical
  let all := rows₀ ++ rows₁
  by_cases full : FullCollision (history all)
  · exact Or.inl full
  by_cases paid : ∃ (c : Compress) (d : Fin 24), PaidCollision (history all) c d
  · exact Or.inr (Or.inl paid)
  have inl : rows₀ ⊆ all := fun _ h => List.mem_append_left _ h
  have inr : rows₁ ⊆ all := fun _ h => List.mem_append_right _ h
  have eq := path_leaf_unique (by decide) full (fun d hd hit => paid ⟨_,⟨d,hd⟩,hit⟩)
    (l.path.mono (history_mono inl)) (r.path.mono (history_mono inr))
  exact Or.inr (Or.inr ⟨oracle.permutation,oracle.compression,index,l.salt,r.salt,a,b,
    fun row hr => inl (l.leaf row hr),fun row hr => inr (r.leaf row hr),by simpa using congrArg pack eq,
    different⟩)

end CommitGolfCandidate.Reconstruction.Binding
