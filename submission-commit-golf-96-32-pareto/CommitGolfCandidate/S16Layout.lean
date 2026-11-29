import CommitGolfCandidate.S16Tree
namespace CommitGolfCandidate.S16
open CommitGolf
set_option Elab.async false
set_option maxHeartbeats 750000
def base : Nat→Nat
  | 0=>4294971424
  | h+1=>base h+96*width (h+1)
def cells (h : Nat) := if h=top then 1 else width (h+1)
def rawSlot (h p k : Nat) := base h+96*p+32*k
def locate (h i : Nat) := rawSlot h (i/radix h) (i%radix h)
structure Slot where
  height : Fin 22
  row : Nat
  lane : Fin 3
  fits : row<cells height
  deriving DecidableEq
def Slot.address (u : Slot) := rawSlot u.height u.row u.lane
def Slot.index (u : Slot) := radix u.height*u.row+u.lane
def Slot.real (u : Slot) := u.lane.val<radix u.height ∧ u.index<width u.height
instance (u : Slot) : Decidable u.real := inferInstanceAs (Decidable (_ ∧ _))

theorem bounds (u : Slot) : 4294971424≤u.address ∧ u.address+32≤5905584160 ∧ u.address%8=0 := by
  have bound : ∀ h : Fin 22,4294971424≤base h ∧ base h+96*cells h≤5905584160 ∧ base h%8=0 := by decide +kernel
  have := bound u.height;have:=u.fits;have:=u.lane.isLt;dsimp [Slot.address,rawSlot];omega

theorem separate (u v : Slot) (ne : u≠v) : u.address+32≤v.address ∨ v.address+32≤u.address := by
  have ordered : ∀ h j : Fin 22,h.val<j.val → base h+96*cells h≤base j := by decide +kernel
  have hu:=u.fits;have hv:=v.fits;have ku:=u.lane.isLt;have kv:=v.lane.isLt
  rcases lt_trichotomy u.height.val v.height.val with hl|eq|hr
  · have:=ordered _ _ hl;left;dsimp [Slot.address,rawSlot];omega
  · have same : u.height=v.height:=Fin.ext eq
    have key : u.row≠v.row ∨ u.lane.val≠v.lane.val := by
      by_contra! e;rcases u with ⟨h,p,k,_⟩;rcases v with ⟨h',p',k',_⟩
      change p=p' ∧ k.val=k'.val at e;obtain ⟨rfl,hk⟩:=e
      have ek:k=k':=Fin.ext hk;subst k';cases same;exact ne rfl
    dsimp [Slot.address,rawSlot];rw [same];omega
  · have:=ordered _ _ hr;right;dsimp [Slot.address,rawSlot];omega

theorem divisor_rows (h : Fin 22) : width h≤radix h*cells h ∧ 1≤radix h ∧ radix h≤3 := by revert h;decide +kernel

def indexSlot (h : Fin 22) (i : Nat) (ok : i<width h) : Slot :=
  let d:=radix h
  let pos:=divisor_rows h
  ⟨h,i/d,⟨i%d,(Nat.mod_lt _ pos.2.1).trans_le pos.2.2⟩,
    (Nat.div_lt_iff_lt_mul pos.2.1).mpr (by rw [Nat.mul_comm];exact ok.trans_le pos.1)⟩

theorem indexSlot_eq {h : Fin 22} {i : Nat} (ok : i<width h) : (indexSlot h i ok).index=i :=
  Nat.div_add_mod i (radix h)
theorem indexSlot_real {h : Fin 22} {i : Nat} (ok : i<width h) : (indexSlot h i ok).real :=
  ⟨Nat.mod_lt _ (divisor_rows h).2.1,by rw [indexSlot_eq];exact ok⟩
theorem slot_unique {h : Fin 22} {i : Nat} (ok : i<width h) (u : Slot) (height : u.height=h) (real : u.real)
    (idx : u.index=i) : u=indexSlot h i ok := by
  rcases u with ⟨h',p,k,fit⟩;change h'=h at height;subst h'
  change radix h*p+k.val=i at idx
  have hk : k.val<radix h:=real.1
  have hp : (radix h*p+k.val)/radix h=p := by
    rw [Nat.mul_add_div (divisor_rows h).2.1,Nat.div_eq_of_lt hk,Nat.add_zero]
  have hm : (radix h*p+k.val)%radix h=k.val:=by simp [Nat.add_mod,Nat.mod_eq_of_lt hk]
  have pEq : i/radix h=p := idx ▸ hp
  have kEq : i%radix h=k.val := idx ▸ hm
  simp only [indexSlot,Slot.mk.injEq,Fin.mk.injEq];exact ⟨trivial,pEq.symm,Fin.ext kEq.symm⟩

end CommitGolfCandidate.S16
