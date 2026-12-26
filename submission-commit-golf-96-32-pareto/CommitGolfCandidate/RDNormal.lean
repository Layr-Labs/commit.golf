import CommitGolfCandidate.RDReads
set_option Elab.async false
set_option maxRecDepth 5000
namespace CommitGolfCandidate.RungD
open CommitGolf
open Late (Trapdoor Levels SaltTape Digest slice)
open S4 S4.Open
private theorem recOn (td : Trapdoor) (t : Levels) (s : SaltTape) (b : Bool) (i : Index)
    (salt : slice td (Late.sharedSaltAddr i) 24=s i) (sib : ∀ h n,h<24 → n<radix h-1 → slice td (siblingAddress i h n) 32=sibling t i.val h n) : rawRecord td b i=mainRecord b t s i := by
  simp only [rawRecord,mainRecord,recordPlaces,List.flatMap_map,Function.comp_def]
  apply List.flatMap_congr
  intro q member;apply congrArg mainBytes
  cases q with
  | none=>simp only [field,fieldAt,salt]
  | some q=>
    obtain ⟨h,n⟩:=q
    simp only [places,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_range,Option.some.injEq,Prod.mk.injEq,
      reduceCtorEq,false_or] at member
    obtain ⟨u,hu,k,hk,e,z⟩:=member
    subst u;subst k
    have within : h<24:=by split at hu <;> omega
    exact congrArg (fun v : Digest=>(if b then bits .byte h else 256,v)) (sib h n within hk)

private def fromField (x : S4.Field) : S5.Field := (x.1,x.2.toNat)
private def wire (x : S5.Field) := (List.range (x.1/8)).map (fun j=>BitVec.ofNat 8 (x.2/2^(8*j)))
private theorem fieldBytesEq (x : S4.Field) : mainBytes x=wire (fromField x) := by
  apply List.map_congr_left;intro j _
  apply BitVec.eq_of_toNat_eq
  simp only [wire,fromField,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]

private theorem recordFields (t : Levels) (s : SaltTape) (i : Index) :
    (S4.record .byte false t s i).map fromField=S5.record t s i false := by
  unfold S4.record S5.record
  simp only [Bool.false_eq_true,ite_false,List.map_cons,List.map_flatMap,List.map_map,Function.comp_def,fromField]
  congr 2
  all_goals exact BitVec.toNat_setWidth_of_le (by decide)

private theorem ordinaryRecord (t : Levels) (s : SaltTape) (i : Index) :
    mainRecord false t s i=(S5.record t s i false).flatMap wire := by
  unfold mainRecord
  rw [←recordFields t s i,List.flatMap_map]
  apply List.flatMap_congr;intro x hx;exact fieldBytesEq x

attribute [local irreducible] RungC.tree S5Hiding.tree List.finRange
theorem ordinaryBytes {o m r after ps} (f : Reads o m r after ps)
    (normal : ps.card≠BATCH) : codedOutput after ps=S5.opening (tree o m r) (R4.pairSalts r) ps := by
  simp only [codedOutput,rawOutput,S5.opening,if_neg normal]
  apply List.flatMap_congr;intro i hi
  have mem:i∈ps:=by simpa only [indices,Finset.mem_sort] using hi
  exact (recOn after (tree o m r) (R4.pairSalts r) false i (f.salts _) (f.sibling i mem)).trans (ordinaryRecord _ _ _)
end CommitGolfCandidate.RungD
