import CommitGolfCandidate.S16Model
import CommitGolfCandidate.LateBinding
set_option Elab.async false
namespace CommitGolfCandidate.S16
open CommitGolf
open Late (Digest Block)
def join (x y z : Digest) : Block := z ++ y ++ x
def lane (row : Block) (i : Nat) : Digest := row.extractLsb' (256*i) 256

theorem join_lanes (x y z : Digest) :
    lane (join x y z) 0=x ∧ lane (join x y z) 1=y ∧ lane (join x y z) 2=z := by
  unfold lane join
  constructor
  · exact BitVec.extractLsb'_append_eq_right
  constructor
  · exact (BitVec.extractLsb'_append_eq_of_le (xhi:=z ++ y) (xlo:=x) (len:=256)
      (by decide : 256 ≤ 256)).trans BitVec.extractLsb'_append_eq_right
  · exact (BitVec.extractLsb'_append_eq_of_le (xhi:=z ++ y) (xlo:=x) (len:=256)
      (by decide : 256 ≤ 512)).trans BitVec.extractLsb'_append_eq_left

def routeRow (h j : Nat) (value first second : Digest) : Block :=
  if h<6 then
    match j%3 with
    | 0=>join value first second
    | 1=>join second value first
    | _=>join first second value
  else if j%2=0 then join value first 0 else join first value 0

theorem route_lane (h j : Nat) (x a b : Digest) : lane (routeRow h j x a b) (j%radix h)=x := by
  by_cases tri:h<6
  · have lim:=Nat.mod_lt j (by decide : 0<3)
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with e|e|e
    · simpa only [routeRow,radix,if_pos tri,e] using (join_lanes x a b).1
    · simpa only [routeRow,radix,if_pos tri,e] using (join_lanes b x a).2.1
    · simpa only [routeRow,radix,if_pos tri,e] using (join_lanes a b x).2.2
  · by_cases e:j%2=0
    · simpa [routeRow,radix,tri,e] using (join_lanes x a 0).1
    · simpa [routeRow,radix,tri,show j%2=1 by omega] using (join_lanes a x 0).2.1

structure Witness where
  value : Entry
  salt : Late.Salt
  sibling : Nat → Nat → Digest

def digestAt (H : Compression) (i : Index) (w : Witness) : Nat → Digest
  | 0=>Late.leaf H (i.val.testBit 0) w.salt w.value
  | h+1=> H (routeRow h (atLevel i h) (digestAt H i w h) (w.sibling h 0) (w.sibling h 1))

def pathRow (H : Compression) (i : Index) (w : Witness) (h : Nat) : Block :=
  routeRow h (atLevel i h) (digestAt H i w h) (w.sibling h 0) (w.sibling h 1)

def pathInputs (H : Compression) (i : Index) (w : Witness) (height : Nat) :=
  Late.inputs H (i.val.testBit 0) w.salt w.value ++ (List.range height).map (pathRow H i w)

theorem extract_collision (H : Compression) (i : Index) (u v : Witness) (diff:u.value≠v.value)
    (height : Nat) (same : digestAt H i u height=digestAt H i v height) :
    ∃ a∈pathInputs H i u height, ∃ b∈pathInputs H i v height,a≠b ∧ H a=H b := by
  induction height with
  | zero=>simpa only [pathInputs,List.range_zero,List.map_nil,List.append_nil] using
      Late.leaf_collision H (i.val.testBit 0) u.salt v.salt u.value v.value diff same
  | succ h ih=>
    change H (pathRow H i u h)=H (pathRow H i v h) at same
    have extend (w : Witness) : pathInputs H i w (h+1)=pathInputs H i w h++[pathRow H i w h]:=by
      simp only [pathInputs,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [extend,extend]
    by_cases e:pathRow H i u h=pathRow H i v h
    · have eq:=congrArg (fun row=>lane row (atLevel i h%radix h)) e
      simp only [pathRow,route_lane] at eq
      obtain ⟨a,ha,b,hb,ne,ab⟩:=ih eq
      exact ⟨a,List.mem_append_left _ ha,b,List.mem_append_left _ hb,ne,ab⟩
    · exact ⟨_,List.mem_append_right _ (by simp),_,List.mem_append_right _ (by simp),e,same⟩
end CommitGolfCandidate.S16
