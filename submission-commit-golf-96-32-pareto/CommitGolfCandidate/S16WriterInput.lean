import CommitGolfCandidate.S16OpenMemory
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (Digest Trapdoor)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer Late.node Fusion.reference
def peerAddr (i : Index) (h n : Nat) :=
  let a:=radix h
  let j:=atLevel i.val h
  rawSlot h (j/a) ((j%a+n+1)%a)
def recordFrom (s : MachineState) (i : Index) (batch : Bool) : Proof :=
  Late.bytes (n:=24) (readBuffer s (Late.sharedSaltAddr i.val) 24) ++
    (descriptors batch).flatMap fun f=>Late.bytes (n:=32) (readBuffer s (peerAddr i f.1 f.2) 32)
def capAddr (xs : List Index) (p : Nat) :=
  let left:=xs.any fun i=>atLevel i.val cap==2*p
  let right:=xs.any fun i=>atLevel i.val cap==2*p+1
  if left || right then locate cap (2*p+(if left && !right then 1 else 0)) else locate (cap+1) p
def bytesFrom (s : MachineState) (ps : Positions) : Proof :=
  let xs:=S4.Open.indices ps
  if ps.card=BATCH then xs.flatMap (fun i=>recordFrom s i true) ++
    (List.range 180).flatMap (fun p=>Late.bytes (n:=32) (readBuffer s (capAddr xs p) 32))
  else xs.flatMap (fun i=>recordFrom s i false)

theorem recordCorrect {o td ps s m r} (known : View o td ps (seen ps) s) (honest : FusedTrapdoor o m r td)
    (i : Index) (selected:i∈ps) (batch : Bool) :
    recordFrom s i batch=record (Fusion.reference o m r) (R4.pairSalts r) i batch := by
  have hi : i.val<16777216:=i.isLt
  have range : 5905584160≤Late.sharedSaltAddr i.val ∧ Late.sharedSaltAddr i.val+24≤7650414624:=by
    dsimp [Late.sharedSaltAddr,Late.rowBase];omega
  have secret:=(known.frame (Late.sharedSaltAddr i.val) 24 (by omega) (Or.inr (by omega))).trans
    ((S4.Open.fixed_in td ps _ _ (by unfold S4.Open.tdBase;omega) range.2).trans (honest.salts i))
  unfold recordFrom;rw [record_form,secret]
  apply congrArg (fun tail : Proof=>Late.bytes (n:=24) (R4.pairSalts r i) ++ tail)
  apply List.flatMap_congr
  rintro ⟨h,n⟩ member
  have under : h<21:=by
    unfold descriptors at member
    obtain ⟨j,hj,hn⟩:=List.mem_flatMap.mp member
    obtain ⟨k,_,eq⟩:=List.mem_map.mp hn
    have e:j=h:=congrArg Prod.fst eq;subst j
    have limit:=List.mem_range.mp hj;cases batch <;> simp only [Bool.false_eq_true,ite_false,ite_true,cap,top] at limit <;> omega
  let u:=peerSlot i ⟨h,under⟩ n
  apply congrArg (Late.bytes (n:=32))
  exact (known.slots m r honest u).trans (selectedPeer (by unfold Fusion.reference;exact honestTree ..) ps i selected ⟨h,under⟩ n)

theorem slotCorrect {o td ps s m r} (known : View o td ps (seen ps) s) (honest : FusedTrapdoor o m r td)
    (xs : List Index) (p : Nat) (bound:p<180) :
    readBuffer s (capAddr xs p) 32=slot (Fusion.reference o m r) xs p := by
  have take (h : Fin 22) (high:3≤h.val) (i : Nat) (valid:i<width h) :
      readBuffer s (locate h i) 32=Late.node (Fusion.reference o m r) h i := by
    let u:=indexSlot h i valid
    have eq : u.index=i :=indexSlot_eq valid
    apply (known.slots m r honest u).trans
    change layered _ _ u=_
    apply (if_pos high).trans
    exact (if_pos (indexSlot_real valid)).trans (congrArg _ eq)
  dsimp only [capAddr,slot]
  split <;> rename_i mark
  · apply take (12:Fin 22) (by decide)
    change 2*p+(if _ then 1 else 0)<360;split <;> omega
  · exact take (13:Fin 22) (by decide) _ bound

theorem bytesCorrect {o td ps s m r} (known : View o td ps (seen ps) s) (honest : FusedTrapdoor o m r td) :
    bytesFrom s ps=opening (Fusion.reference o m r) (R4.pairSalts r) ps := by
  let xs:=S4.Open.indices ps
  have recordsEq (b : Bool) : xs.flatMap (fun i=>recordFrom s i b)=xs.flatMap (fun i=>record (Fusion.reference o m r) (R4.pairSalts r) i b):=by
    apply List.flatMap_congr;intro i hi
    exact recordCorrect known honest i ((Finset.mem_sort (·≤·)).mp hi) b
  dsimp only [bytesFrom,opening]
  split <;> rename_i hit
  · apply congrArg₂ List.append (recordsEq true);apply List.flatMap_congr;intro p hp
    exact congrArg (Late.bytes (n:=32)) (slotCorrect known honest xs p (List.mem_range.mp hp))
  · exact recordsEq false
end CommitGolfCandidate.S16.Open
