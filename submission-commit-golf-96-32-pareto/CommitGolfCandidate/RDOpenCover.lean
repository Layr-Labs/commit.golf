import CommitGolfCandidate.RDOpenView
import CommitGolfCandidate.S4WideMove
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W Moved byte indexBase)
open RungA (Cover Cell tdAddress readEqual Novisit)
open Late (levelCount nodeAddress)
def copied (C : Cover) (i : Index) : Cover := fun h j=>C h j ∨ (h=0 ∧ j/3=i.val/3)
/-- Only the path node at levels 2, 3 and 4 of a complete group is skipped. -/
def needed (i : Index) (h j : Nat) : Prop :=
  i.val ≥ 16777200 ∨ h = 1 ∨ j ≠ S4.nodeIndex i.val h

def bank (C : Cover) (i : Index) (g h n : Nat) : Cover := fun u v =>
  C u v ∨ (0 < u ∧ needed i u v ∧ halfFront (fun _ _ => False) g h n u v)

def seen (xs : List Index) : Cover := fun h j =>
  ∃ i ∈ xs, 0 < h ∧ needed i h j ∧ inHalf (i.val/48) h j
/-- Leaf triples copied to the trapdoor leaf area (ordinary mode only). -/
def leaves (xs : List Index) : Cover := fun h j=>∃ i∈xs,h=0 ∧ j/3=i.val/3
def withLeaves (A B : List Index) : Cover := fun h j=>seen A h j ∨ leaves B h j
def full (xs : List Index) : Cover := withLeaves xs xs
theorem noLeaves (A : List Index) (h j : Nat) : seen A h j ↔ withLeaves A [] h j := by
  simp [withLeaves,leaves]
theorem copiedStep (A B : List Index) (i : Index) (h j : Nat) :
    copied (withLeaves A B) i h j ↔ withLeaves A (B++[i]) h j := by
  simp only [copied,withLeaves,leaves,List.mem_append,List.mem_singleton]
  constructor
  · rintro ((p|⟨a,m,p⟩)|p)
    · exact Or.inl p
    · exact Or.inr ⟨a,Or.inl m,p⟩
    · exact Or.inr ⟨i,Or.inr rfl,p⟩
  · rintro (p|⟨a,m|rfl,p⟩)
    · exact Or.inl (Or.inl p)
    · exact Or.inl (Or.inr ⟨a,m,p⟩)
    · exact Or.inr p
theorem seenFull {xs : List Index} {h j : Nat} (p : seen xs h j) : full xs h j := Or.inl p
theorem before {C i g u v} : C u v ↔ bank C i g 1 0 u v := by
  simp only [bank,halfFront,false_or];constructor
  · exact Or.inl
  · rintro (old|⟨pos,_,grp,lt|⟨eq,lt⟩⟩);exact old;omega;omega

theorem entered {C i g h n} (pos : 0<h) (bh : h<5) (bn : n<halfSize h)
    (real : halfBase g h+n<levelCount h) (keep : needed i h (halfBase g h+n)) :
    ∀ u v,Cell (bank C i g h n) h (halfBase g h+n) u v ↔ bank C i g h (n+1) u v := by
  intro u v
  unfold Cell bank
  rw [← halfValidStep (fun _ _ => False) g h n bh bn real u v]
  unfold Cell
  by_cases e : u=h ∧ v=halfBase g h+n
  · obtain ⟨rfl,rfl⟩:=e; simp [pos,keep]
  · simp [e]

theorem omitted {C i g h n} (bh : h<5) (bn : n<halfSize h)
    (real : halfBase g h+n<levelCount h) (absent : ¬needed i h (halfBase g h+n)) :
    ∀ u v,bank C i g h n u v ↔ bank C i g h (n+1) u v := by
  intro u v;unfold bank
  rw [← halfValidStep (fun _ _ => False) g h n bh bn real u v]
  unfold Cell
  by_cases e : u=h ∧ v=halfBase g h+n
  · obtain ⟨rfl,rfl⟩:=e; simp [absent]
  · simp [e]

theorem skipped {C i g h n} (bad:levelCount h≤halfBase g h+n) :
    ∀ u v,bank C i g h n u v ↔ bank C i g h (n+1) u v := by
  intro u v;unfold bank;rw [halfSkip _ _ _ _ bad]
theorem nextBank {C i g h u v} : bank C i g h (halfSize h) u v ↔ bank C i g (h+1) 0 u v := by
  unfold bank;rw [halfEnd]
theorem allDone (xs : List Index) (i : Index) (h j : Nat) :
    bank (seen xs) i (i.val/48) 5 0 h j ↔ seen (xs++[i]) h j := by
  simp only [bank,seen,halfFront,false_or,List.mem_append,List.mem_singleton]
  constructor
  · rintro (⟨a,mem,p⟩|⟨pos,keep,grp,_⟩)
    · exact ⟨a,Or.inl mem,p⟩
    · exact ⟨i,Or.inr rfl,⟨pos,keep,grp⟩⟩
  · rintro ⟨a,old|rfl,p⟩
    · exact Or.inl ⟨a,old,p⟩
    · exact Or.inr ⟨p.1,p.2.1,p.2.2,Or.inl p.2.2.1⟩
theorem View.copied {o td ps C s u} (v:View o td ps C s) (i : Index)
    (move:Moved s u (triple (i.val/3)) (tdAddress+96*(i.val/3)) 96) :
    View o td ps (copied C i) u := by
  let p:=i.val/3
  let dst:=tdAddress+96*p
  let src:=triple p
  have lim:i.val<16777216:=i.isLt
  have bl:4294971424≤dst ∧ dst+96≤4831842400:=by dsimp [dst,p,tdAddress];omega
  have map (q : Nat) (b:q<2^36):byte u q=(if dst≤q ∧ q<dst+96 then byte s (src+(q-dst)) else byte s q):=move q (by omega)
  refine ⟨?_,?_,?_⟩
  · rintro h j (old|⟨rfl,g⟩);exact v.valid _ _ old;exact ⟨by decide,by change j<16777218;omega⟩
  · intro h j hit m r f
    by_cases local_:h=0 ∧ j/3=p
    · obtain ⟨rfl,grp⟩:=local_
      have b:j<LENGTH+2:=by change j<16777218;dsimp [p] at grp;omega
      have adr:nodeAddress 0 j=dst+32*(j%3):=by rw [Late.leafAddress];dsimp [dst,tdAddress];omega
      have off:cache j=src+32*(j%3):=by unfold cache;rw [grp]
      have moved:readBuffer u (nodeAddress 0 j) 32=readBuffer s (cache j) 32:=by
        rw [adr,off]
        unfold readBuffer
        apply congrArg (BitVec.ofNat _);apply Finset.sum_congr rfl;intro k hk
        have bk:=Finset.mem_range.mp hk
        have qr:=map (dst+32*(j%3)+k) (by omega)
        rw [if_pos (by omega),show src+(dst+32*(j%3)+k-dst)=src+32*(j%3)+k by omega] at qr
        exact congrArg (fun v : Byte=>v.toNat*2^(8*k)) qr
      have bound:=cache_fit j b
      exact moved.trans ((v.afterLow _ _ ((by decide : 5335159072≤Late.rowBase).trans bound.1) (bound.2.trans (by decide))).trans (f.leaves j b))
    · have old:=hit.resolve_right local_
      obtain ⟨bh,bj⟩:=v.valid _ _ old
      have bx:=bounds bh bj
      have sep:nodeAddress h j+32≤dst ∨ dst+96≤nodeAddress h j:=by
        by_cases z:h=0
        · subst h;rw [Late.leafAddress];dsimp [dst,tdAddress];omega
        · right;have ge:=Late.levelOffset_mono (a:=1) (b:=h) (by omega)
          change 536870976≤Late.levelOffset h at ge;unfold nodeAddress;omega
      exact (readEqual _ _ (fun a ba=>(map _ (by omega)).trans (if_neg (by omega)))).trans (v.nodes _ _ old m r f)
  · intro q b outside
    have away:¬(dst≤q ∧ q<dst+96):=by
      intro inside
      let z:=(q-dst)/32
      have l:z<3:=by dsimp [z];omega
      have covered:Opener.copied C i 0 (3*p+z):=Or.inr ⟨rfl,by change (3*p+z)/3=p;omega⟩
      have sep:=outside _ _ covered
      rw [Late.leafAddress] at sep
      dsimp [dst,tdAddress,z] at *;omega
    exact ((map _ b).trans (if_neg away)).trans (v.frame _ b (fun h j p=>outside _ _ (Or.inl p)))
end CommitGolfCandidate.RungD.Opener
