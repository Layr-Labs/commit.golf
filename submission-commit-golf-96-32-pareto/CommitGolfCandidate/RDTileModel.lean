import CommitGolfCandidate.RDFacts
import CommitGolfCandidate.R4Tree
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf R4
def position (t j : Nat) : Index := ⟨(96*t+j)%LENGTH,Nat.mod_lt _ (by decide)⟩
def inputs (o : Oracle) (m : Message) (r : Tape) (t : Nat) : Inputs where
  first j := let v:=m (position t j);leafAInput (o.compression (leafUInput v)) v
  second j := leafBInput (m (position t j))
  salt j := pairSalts r (position t j)
  count := min 96 (LENGTH-96*t)
def capacity (h : Nat) := 96/S4.span h
private theorem geometry (t j h : Nat) (bh:h≤6) (room:j<capacity h) :
    (S4.span h*j<min 96 (LENGTH-96*t) ↔ capacity h*t+j<Late.levelCount h) := by
  interval_cases h <;> norm_num [capacity,S4.span,Late.levelCount,S4.width,LENGTH,LOG_LENGTH] at room ⊢ <;> omega
private theorem radixFit (h : Nat) (bh:h<6) : capacity h=S4.radix h*capacity (h+1) := by
  interval_cases h <;> decide
attribute [local irreducible] localNode Late.treeNode RungA.leafAt
theorem local_ref (o : Oracle) (m : Message) (r : Tape) (t h j : Nat) (bh:h≤6) (room:j<capacity h) :
    localNode o.compression (inputs o m r t) h j=Late.treeNode o.compression (fun k=>Chained.pad30 (RungA.leafAt o m r k)) h (capacity h*t+j) := by
  let d:=inputs o m r t
  change localNode o.compression d h j=_
  have geo:=geometry t j h bh room
  induction h generalizing j with
  | zero=>
    change (1*j<d.count ↔ 96*t+j<LENGTH) at geo
    rw [localNode,RungA.t0]
    by_cases ok:j<d.count
    · have fit:=geo.mp (by omega)
      have ix:(position t j).val=96*t+j:=Nat.mod_eq_of_lt fit
      have parity:(position t j).val.testBit 0=j.testBit 0 := by rw [ix];simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one];rw [show (96*t+j)%2=j%2 by omega]
      refine (if_pos ok).trans ?_
      rw [if_pos (show capacity 0*t+j<Late.levelCount 0 from fit)]
      change _=Chained.pad30 (RungA.leafAt o m r (96*t+j))
      rw [←ix,RungA.leafAt_eq]
      unfold RungA.finalRow
      rw [parity]
      rfl
    · refine (if_neg ok).trans ?_
      rw [if_neg (show ¬capacity 0*t+j<Late.levelCount 0 from fun v=>ok (by have:=geo.mpr v;omega))]
  | succ h ih=>
    let ar:=S4.radix h
    let idx:=capacity (h+1)*t+j
    have lo:h<6:=by omega
    have ch (k : Nat) (hk:k<ar) :
        localNode o.compression d h (ar*j+k)=Late.treeNode o.compression (fun k=>Chained.pad30 (RungA.leafAt o m r k)) h (ar*idx+k) := by
      have lim:=Nat.mul_le_mul_left ar (show j+1≤capacity (h+1) from room)
      rw [Nat.mul_succ] at lim
      have cap:capacity h=ar*capacity (h+1):=radixFit h lo
      have b:ar*j+k<capacity h:=by omega
      have prev:=ih _ (by omega) b (geometry _ _ _ (by omega) b)
      have addr:capacity h*t+(ar*j+k)=ar*idx+k:=by rw [cap];dsimp [idx];ring
      rw [addr] at prev
      exact prev
    rw [localNode,RungA.tn]
    unfold realNode
    by_cases ok:S4.span (h+1)*j<d.count
    · rw [if_pos (decide_eq_true ok),if_pos (geo.mp ok)]
      apply congrArg (fun v : Late.Block=>S4.retained S4.active (h+1) (o.compression v))
      have c0:=ch 0 (by dsimp [ar,S4.radix];split <;> decide)
      have c1:=ch 1 (by dsimp [ar,S4.radix];split <;> decide)
      simp only [Nat.add_zero] at c0
      unfold S4.row
      dsimp only [ar,idx] at c0 c1
      rw [c0,c1]
      by_cases z:h=0
      · rw [if_pos z,if_pos z,ch 2 (by dsimp [ar,S4.radix];rw [if_pos z];decide)]
      · rw [if_neg z,if_neg z]
    · rw [if_neg (by simpa using ok),if_neg (fun a=>ok (geo.mpr a))]
end CommitGolfCandidate.RungD.Tile
