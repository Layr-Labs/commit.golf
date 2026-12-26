import CommitGolfCandidate.WireCodec
import CommitGolfCandidate.Layout2CapCodec

namespace CommitGolfCandidate.Wire
open CommitGolf Layout2
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

private def loc (r a : Nat) := phaseBase r+174+a

/-- The two physical holes are in dword 3 of the 184 byte quartet window.
The first seven words of the rearrangement are independent of the selector. -/
private theorem local_index : ∀ r : Fin 4, ∀ a : Fin 2, ∀ q : Fin 4,
    534*r.val+Quartet.within true q (Quartet.window r.val) (40+2*((r.val+3)%4)+a.val)=
      loc r.val a.val := by decide +kernel
private theorem source_bits : ∀ r : Fin 4, ∀ a : Fin 2, ∀ b : Fin 8,
    encTables 4 (8*loc r.val a.val+b.val)=8*(534*r.val+174+a.val)+b.val := by decide +kernel
private theorem bounded : ∀ r : Fin 4, ∀ a : Fin 2, loc r.val a.val<2136 := by decide +kernel

private theorem index (qs : Quartet.Selectors) (i : Nat) (hi : i<256) :
    Quartet.index true 128 qs (hole i)=2136*(i/8)+loc (i/2%4) (i%2) := by
  have u := hole_bound hi
  rw [Quartet.index,ite_eq_left (by omega)]
  have x : hole i/534=i/2 := by unfold hole;omega
  have y : hole i%534=40+2*((i/2%4+3)%4)+i%2 := by unfold hole;simp only [Nat.mod_add_mod];omega
  have z : Quartet.window (i/2)=Quartet.window (i/2%4) := by unfold Quartet.window;omega
  rw [x,y];dsimp only;rw [z]
  have l:=local_index ⟨i/2%4,by omega⟩ ⟨i%2,by omega⟩ (qs (i/2))
  dsimp only at l
  have div : i/2/4=i/8 := by rw [Nat.div_div_eq_div_mul]
  omega

theorem clean_encoded (p : Positions) (P : Proof) (k : p.card=128) (fit : 68352≤P.length)
    (clean : ∀ j<128,∀ a<2,view P (534*j+174+a)=0) (i : Nat) (hi : i<256) :
    view (Cap.encoder p P) (hole i)=0 := by
  have u:=hole_bound hi
  unfold view Cap.encoder Quartet.encoder
  rw [k, Cap.read_transform _ _ _ _ (by simpa using u.trans_le fit),ite_eq_right (by omega),
    Quartet.read_transform _ _ _ _ _ (by simpa using fit) (by simpa using u.trans_le fit),index _ i hi]
  let r : Fin 4:=⟨i/2%4,by omega⟩
  let a : Fin 2:=⟨i%2,by omega⟩
  have bound : loc (i/2%4) (i%2)<2136:=bounded r a
  rw [convert_read _ _ _ _ (by omega),at_block _ _ _ 4 _ _ bound (by omega) (by unfold blockSize;rw [ite_eq_left (by omega)])]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [gather_bit _ _ _ _ _ hb, source_bits r a ⟨b,hb⟩]
  have pos : 2136*(i/8)+(8*(534*r.val+174+a.val)+b)/8=534*(i/2)+174+i%2 := by dsimp [r,a];omega
  change (view P _).getLsbD _=_
  rw [pos,clean _ (by omega) _ (by omega)];simp
end CommitGolfCandidate.Wire
