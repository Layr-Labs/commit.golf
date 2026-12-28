import CommitGolfCandidate.S16Trapdoor
import CommitGolfCandidate.S16Wire
namespace CommitGolfCandidate.S16.Open
open CommitGolf
open Late (Digest Levels SaltTape)
set_option Elab.async false
set_option maxHeartbeats 400000
abbrev Cover := Nat→Nat→Prop
def members (h : Nat) := 54/3^h
def inGroup (g h j : Nat) := h<3 ∧ j<width h ∧ j/members h=g
def seen (ps : Positions) : Cover := fun h j=>∃ i∈ps,inGroup (i.val/54) h j
def physical (tr : Levels) (u : Slot) := if u.real then Late.node tr u.height u.index else 0
noncomputable def layered (tr : Levels) (C : Cover) (u : Slot) : Digest := by
  classical
  exact if u.height.val≥3 then physical tr u else
    if u.real then if C u.height u.index then Late.node tr u.height u.index else 0 else 0

theorem atBound (i : Index) (h : Fin 22) : atLevel i h<width h := by
  have bound : ∀ h : Fin 22,0<span h ∧ LENGTH≤width h*span h :=by decide +kernel
  exact (Nat.div_lt_iff_lt_mul (bound h).1).mpr (i.isLt.trans_le (bound h).2)

def peerSlot (i : Index) (h : Fin 21) (n : Nat) : Slot :=
  let hf : Fin 22:=⟨h.val,by have:=h.isLt;omega⟩
  let d:=radix h
  let j:=atLevel i h
  let v:=(j%d+n+1)%d
  let u:=indexSlot hf j (atBound i hf)
  ⟨hf,u.row,⟨v,(Nat.mod_lt _ (divisor_rows hf).2.1).trans_le (divisor_rows hf).2.2⟩,u.fits⟩

theorem peerGroup (i : Index) (h : Fin 21) (k : Nat) (low : h.val<3) (u : (peerSlot i h k).real) :
    inGroup (i.val/54) h (peerSlot i h k).index := by
  refine ⟨low,u.2,?_⟩
  let j:=i.val
  change (radix h * (atLevel j h / radix h) + ((atLevel j h % radix h+k+1)%radix h))/members h=j/54
  rcases h with ⟨h,hh⟩;change h<3 at low
  interval_cases h <;> norm_num [atLevel,span,members,radix] <;> omega

theorem selectedPeer {H m s tr} (treeOK : HonestTree H m s tr) (ps : Positions) (i : Index) (inside : i∈ps)
    (h : Fin 21) (k : Nat) : layered tr (seen ps) (peerSlot i h k)=peer tr i h k := by
  let u:=peerSlot i h k
  have key : peer tr i h k=Late.node tr u.height u.index:=rfl
  rw [key]
  have phys : physical tr u=Late.node tr u.height u.index:=by
    by_cases kept:u.real
    · exact if_pos kept
    · have existsLane : u.lane.val<radix u.height:=Nat.mod_lt _ (divisor_rows u.height).2.1
      have out : width u.height≤u.index:=by by_contra! e;exact kept ⟨existsLane,e⟩
      exact (if_neg kept).trans (treeOK.missing _ (by change h.val≤21;omega) _ out).symm
  by_cases high:3≤h.val
  · exact (if_pos high).trans phys
  · have small : h.val<3:=by omega
    change layered tr (seen ps) u=Late.node tr u.height u.index
    rw [layered,if_neg (show ¬ 3≤u.height.val from high)]
    by_cases real:u.real
    · exact (if_pos real).trans (if_pos ⟨i,inside,peerGroup i h k small real⟩)
    · have miss : physical tr u=0:=if_neg real
      exact (if_neg real).trans (miss.symm.trans phys)

end CommitGolfCandidate.S16.Open
