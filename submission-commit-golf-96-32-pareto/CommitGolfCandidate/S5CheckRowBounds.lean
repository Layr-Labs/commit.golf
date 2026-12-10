import CommitGolfCandidate.S5CheckCursor
import CommitGolfCandidate.S5CheckRowSites
import CommitGolfCandidate.S16CheckParent

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv
def parentFuel (_ : Nat):=10
def pathDepth (b : Bool) := if b then 12 else 21
def layerFuel (b : Bool) (h : Nat) :=
  24+(S16.radix h-1)*((if h<6 then 4 else 3)+(if b then 438 else 9))+6+parentFuel h
def pathFuel (b : Bool) (h n : Nat) := ((List.range' h n).map (layerFuel b)).sum
def pathCalls (h n : Nat) := ((List.range' h n).map levelCalls).sum
set_option maxHeartbeats 4000000 in
theorem path_limits : pathFuel false 0 21≤3500 ∧ pathFuel true 0 12≤10000 ∧ pathCalls 0 21=21 ∧ pathCalls 0 12=12 := by decide +kernel

theorem rowNumbers (p : RowSite) : p.radix=(if p.height.val<6 then 3 else 2) ∧ 2≤p.radix ∧ p.radix≤3 ∧
    p.peerOps.length=(if p.height.val<6 then 4 else 3) ∧ S16.VerifyAuth.bits p.height.val≤256 ∧
    S16.VerifyAuth.layerBits p.height.val+(p.radix-1)*S16.VerifyAuth.bits p.height.val=S16.VerifyAuth.layerBits (p.height.val+1) :=
  (by decide +kernel : ∀ q : RowSite,q.radix=(if q.height.val<6 then 3 else 2) ∧ 2≤q.radix ∧ q.radix≤3 ∧
    q.peerOps.length=(if q.height.val<6 then 4 else 3) ∧ S16.VerifyAuth.bits q.height.val≤256 ∧
    S16.VerifyAuth.layerBits q.height.val+(q.radix-1)*S16.VerifyAuth.bits q.height.val=S16.VerifyAuth.layerBits (q.height.val+1)) p

structure InputSize (x : CheckInput) (p : RowSite) (r : Nat) : Prop where
  row : r<x.positions.card
  mode : p.batch=decide (x.positions.card=BATCH)
  allowed : p.allowed=true

theorem InputSize.budget {x p r} (s : InputSize x p r) {k : Nat} (kbound : k<p.radix-1) :
    (p.batch=true → peerBit r p.height.val+k*S16.VerifyAuth.bits p.height.val+S16.VerifyAuth.bits p.height.val≤8*82560) ∧
    (p.batch=false → proofBase+(peerOffset r p.height.val+32*k)+32≤MEMORY_BYTES) ∧
    (peerOffset r p.height.val+32*k)%8=0 := by
  have room : S16.VerifyAuth.layerBits p.height.val+k*256+256≤4800 ∨ p.batch=false :=
    (by decide +kernel : ∀ q : RowSite,∀ j : Fin 2,q.allowed=true → j.val<q.radix-1 →
      S16.VerifyAuth.layerBits q.height.val+j.val*256+256≤4800 ∨ q.batch=false) p
      ⟨k,by have:=(rowNumbers p).2.2.1;omega⟩ s.allowed kbound
  have field : 24+32*(p.height.val+min p.height.val 6)+32*k+32≤888 :=
    (by decide +kernel : ∀ q : RowSite,∀ j : Fin 2,j.val<q.radix-1 → 24+32*(q.height.val+min q.height.val 6)+32*j.val+32≤888)
      p ⟨k,by have:=(rowNumbers p).2.2.1;omega⟩ kbound
  have high:x.positions.card≤16777216:=by change x.positions.card≤LENGTH;simpa using Finset.card_le_univ x.positions
  obtain ⟨within,mode,allowed⟩:=s
  refine ⟨?_,?_,?_⟩
  · intro yes
    have count:x.positions.card=128:=of_decide_eq_true (mode.symm.trans yes)
    rcases room with room|no
    · dsimp [peerBit,S16.VerifyAuth.bit,S16.VerifyAuth.bits];omega
    · simp_all
  · intro _;dsimp [peerOffset,S16.VerifyAuth.offset,proofBase,MEMORY_BYTES];omega
  · dsimp [peerOffset,S16.VerifyAuth.offset];omega

theorem peer_bit_next (p : RowSite) (r : Nat) :
    peerBit r p.height.val+(p.radix-1)*S16.VerifyAuth.bits p.height.val=peerBit r (p.height.val+1) := by
  unfold peerBit S16.VerifyAuth.bit;rw [Nat.add_assoc,(rowNumbers p).2.2.2.2.2]
theorem peer_offset_next (p : RowSite) (r : Nat) :
    peerOffset r p.height.val+32*(p.radix-1)=peerOffset r (p.height.val+1) := by
  have shape : 24+32*(p.height.val+min 6 p.height.val)+32*(p.radix-1)=24+32*(p.height.val+1+min 6 (p.height.val+1)):=
    (by decide +kernel : ∀ q : RowSite,24+32*(q.height.val+min 6 q.height.val)+32*(q.radix-1)=24+32*(q.height.val+1+min 6 (q.height.val+1))) p
  dsimp [peerOffset,S16.VerifyAuth.offset];rw [Nat.min_comm 6 p.height.val,Nat.min_comm 6 (p.height.val+1)] at shape;omega
end CommitGolfCandidate.S5Machine.Check
