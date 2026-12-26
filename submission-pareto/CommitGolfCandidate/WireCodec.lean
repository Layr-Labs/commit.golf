import CommitGolf.Programs

/-! Marker-free depth-21 tail exchange. Each four-record block contains four
little-endian slots. The inverse is defined even for a hostile byte string. -/
namespace CommitGolfCandidate.Wire
open CommitGolf
set_option autoImplicit false
set_option maxHeartbeats 1200000

def hole (i : Nat) := 534*(i/2)+40+2*((i/2+3)%4)+i%2
def slot (q : Nat) := 2*(q/534)+q%2

theorem slot_hole (i : Nat) : slot (hole i)=i := by unfold slot hole;omega
theorem hole_bound {i : Nat} (hi : i<256) : hole i<68352 := by unfold hole;omega
theorem hole_block (i b : Nat) : hole (8*b+i)=2136*b+hole i := by unfold hole;omega

def long (l : Nat) : Prop := l=71922 ∨ l=71952 ∨ l=71982 ∨ l=72012 ∨ l=72042 ∨
    l=72072 ∨ l=72102 ∨ l=72132 ∨ l=72159
instance (l : Nat) : Decidable (long l) := by unfold long;infer_instance

theorem range_long {l : Nat} (h : long l) : 71922≤l ∧ l≤72159 := by unfold long at h;omega

def size (k f : Nat) := 534*k+(30*f-2*(f/8))-(if k=128 ∧ f=128 then 1 else 0)

theorem batch (f : Nat) (cap : f≤128) : size 128 f≤71903 ∨ long (size 128 f) := by
  unfold size long;split_ifs <;> omega

theorem aligned (k f : Nat) (cap : f≤128) (phase : k%4=0) (hit : long (size k f)) : k=128 := by
  have z := range_long hit
  have m : 128≤k ∧ k≤132 := by unfold size at z; split_ifs at z <;> omega
  by_contra bad
  have ke : k=132 := by omega
  subst k
  unfold size long at hit;split_ifs at hit <;> omega

theorem disjoint (f : Nat) (cap : f≤128) : ¬long (size 128 f+256) := by
  unfold size long;split_ifs <;> omega

def cut (k l : Nat) : Prop := k=128 ∧ long l
instance (k l : Nat) : Decidable (cut k l) := by unfold cut;infer_instance

def limit (k l : Nat) := if cut k l then l-256 else l

theorem small (f : Nat) (cap : f≤128) : limit 128 (size 128 f)≤71903 := by
  unfold limit;split
  · rename_i yes;have := range_long yes.2;omega
  · rename_i no;exact (batch f cap).resolve_right (fun h => no ⟨rfl,h⟩)

abbrev Bytes := Nat → Byte
def view (P : Proof) : Bytes := fun q => P[q]?.getD 0

def prefixByte (back : Bool) (l n : Nat) (src : Bytes) (q : Nat) : Byte :=
  if slot q<n ∧ q=hole (slot q) then (if back then 0 else src (l+slot q)) else src q

def frame (back : Bool) (l n : Nat) (src : Bytes) (q : Nat) : Byte :=
  if back=true ∧ l≤q ∧ q<l+n then src (hole (q-l)) else prefixByte back l n src q

theorem initial (back : Bool) (l : Nat) (src : Bytes) (q : Nat) : frame back l 0 src q=src q := by
  unfold frame prefixByte;split_ifs <;> first | rfl | omega

theorem step (back : Bool) (l n : Nat) (src : Bytes) (q : Nat) (lo : 68352≤l) (hn : n<256) :
    frame back l (n+1) src q = if q=hole n then (if back then 0 else src (l+n))
      else if back=true ∧ q=l+n then src (hole n) else frame back l n src q := by
  have h:=hole_bound hn
  unfold frame prefixByte
  by_cases a : q=hole n
  · subst q;rw [slot_hole];split_ifs <;> first | rfl | omega
  by_cases b : q=l+n
  · subst q
    have r : ¬ (slot (l+n)<n+1 ∧ l+n=hole (slot (l+n))) := by
      intro x;have := hole_bound (i:=slot (l+n)) (by omega);omega
    have r2 : ¬ (slot (l+n)<n ∧ l+n=hole (slot (l+n))) := fun x=>r ⟨by omega,x.2⟩
    rw [show l+n-l=n by omega, if_neg r, if_neg r2]
    cases back <;> simp [show l+n≠hole n by omega,show l+n<l+(n+1) by omega]
  have c : (slot q<n+1 ∧ q=hole (slot q)) ↔ (slot q<n ∧ q=hole (slot q)) := by
    constructor
    · rintro ⟨x,y⟩; exact ⟨by by_contra bad;rw [show slot q=n by omega] at y;contradiction,y⟩
    · exact fun h=>⟨by omega,h.2⟩
  have eq : (back=true ∧ l≤q ∧ q<l+(n+1)) ↔ (back=true ∧ l≤q ∧ q<l+n) := by
    constructor <;> intro x <;> exact ⟨x.1,x.2.1,by omega⟩
  simp only [eq,c,a,b,and_false,ite_false]

theorem untouched (back : Bool) (l n : Nat) (src : Bytes) (lo : 68352≤l) (hn : n<256) :
    frame back l n src (if back then hole n else l+n)=src (if back then hole n else l+n) := by
  have := hole_bound hn
  cases back
  · have t : ¬(slot (l+n)<n ∧ l+n=hole (slot (l+n))) := by
      intro a;have := hole_bound (i:=slot (l+n)) (by omega);omega
    simp [frame,prefixByte,t]
  · simp [frame,prefixByte,slot_hole,show ¬l≤hole n by omega]

def emit (back : Bool) (l : Nat) (P : Proof) : Proof :=
  (List.range (if back then l+256 else l)).map (frame back l 256 (view P))

@[simp] theorem emit_len (back : Bool) (l : Nat) (P : Proof) :
    (emit back l P).length=(if back then l+256 else l) := by simp [emit]

theorem emit_read (back : Bool) (l : Nat) (P : Proof) (q : Nat) (hq : q<(if back then l+256 else l)) :
    view (emit back l P) q=frame back l 256 (view P) q := by simp [view,emit,hq]

def pack (k : Nat) (P : Proof) := if cut k P.length then emit false (P.length-256) P else P

def expand (i : CheckInput) : CheckInput := {i with proof := if cut i.positions.card (i.proof.length+256) then emit true i.proof.length i.proof else i.proof}

theorem expand_fits (i : CheckInput) (fits : i.proof.length≤8959041024) :
    (expand i).proof.length≤8959041024 := by
  unfold expand;dsimp;split
  · rename_i h;have := range_long h.2;simp;omega
  · exact fits

theorem expand_large (i : CheckInput) (big : ¬i.proof.length≤8959041024) : expand i=i := by
  have no : ¬cut i.positions.card (i.proof.length+256) := by intro h;have:=range_long h.2;omega
  simp [expand,no]

theorem roundtrip (l : Nat) (P : Proof) (lo : 68352≤l) (len : P.length=l+256)
    (clean : ∀ j<256, view P (hole j)=0) : emit true l (emit false l P)=P := by
  apply List.ext_getElem
  · simp [len]
  intro q hq hp
  suffices view (emit true l (emit false l P)) q=view P q by simpa only [view,List.getElem?_eq_getElem hq,List.getElem?_eq_getElem hp,Option.getD_some] using this
  rw [emit_read _ _ _ _ (by simp;omega)]
  by_cases low : q<l
  · simp only [frame,show ¬l≤q by omega,false_and,and_false,if_false,prefixByte,if_true]
    split
    · rename_i h;exact (congrArg (view P) h.2).trans (clean _ h.1) |>.symm
    · rename_i h;rw [emit_read _ _ _ _ low];simp [frame,prefixByte,h]
  · have late : q-l<256 := by omega
    rw [frame,if_pos ⟨rfl,by omega,by omega⟩,emit_read _ _ _ _ (by simpa using (hole_bound late).trans_le lo)]
    simp [frame,prefixByte,slot_hole,late,show l+(q-l)=q by omega]

theorem recover (i : CheckInput) (f : Nat) (cap : f≤128) (len : i.proof.length=size i.positions.card f)
    (clean : cut i.positions.card i.proof.length → ∀ j<256, view i.proof (hole j)=0) :
    expand {i with proof:=pack i.positions.card i.proof}=i := by
  by_cases hit : cut i.positions.card i.proof.length
  · have := range_long hit.2
    have h : cut i.positions.card (i.proof.length-256+256) := by rwa [Nat.sub_add_cancel (by omega)]
    simp only [pack,if_pos hit,expand,emit_len,Bool.false_eq_true,if_false,if_pos h]
    rw [roundtrip (i.proof.length-256) i.proof (by omega) (by omega) (clean hit)]
  · have no : ¬cut i.positions.card (i.proof.length+256) := by
      intro h;apply disjoint f cap;rw [←h.1,←len];exact h.2
    simp [pack,hit,expand,no]
end CommitGolfCandidate.Wire
