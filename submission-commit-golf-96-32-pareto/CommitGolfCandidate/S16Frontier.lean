import CommitGolfCandidate.S16OpenMemory
import CommitGolfCandidate.RungAArithmetic
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt Digest)
set_option Elab.async false
set_option maxHeartbeats 220000
attribute [local irreducible] readBuffer S16.tree Fusion.reference Late.node RungA.DetRun
theorem sizePositive {h : Nat} (bh : h<3) : 0<members h:=by interval_cases h <;> decide
theorem frontierZero (C : Cover) (g h j : Nat) : C h j ↔ frontier C g 0 0 h j := by simp [frontier]
theorem frontierValidStep (C : Cover) (g h n : Nat) (bh : h<3) (bn : n<members h) (real : baseIndex g h+n<width h) :
    ∀ u v, plus (frontier C g h n) h (baseIndex g h+n) u v ↔ frontier C g h (n+1) u v := by
  intro u v
  have pos:=sizePositive bh
  constructor
  · rintro (before|⟨rfl,rfl⟩)
    · rcases before with old|⟨grp,edge⟩
      · exact Or.inl old
      · exact Or.inr ⟨grp,by rcases edge with prev|⟨rfl,lt⟩;exact Or.inl prev;exact Or.inr ⟨rfl,by omega⟩⟩
    · refine Or.inr ⟨⟨bh,real,?_⟩,Or.inr ⟨rfl,?_⟩⟩ <;> unfold baseIndex
      · rw [Nat.mul_add_div pos,Nat.div_eq_of_lt bn,Nat.add_zero]
      · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bn];omega
  · rintro (old|⟨grp,edge⟩)
    · exact Or.inl (Or.inl old)
    · rcases edge with prev|⟨equal,lt⟩
      · exact Or.inl (Or.inr ⟨grp,Or.inl prev⟩)
      · subst u
        by_cases done:v%members h<n
        · exact Or.inl (Or.inr ⟨grp,Or.inr ⟨rfl,done⟩⟩)
        · have e:=Nat.div_add_mod v (members h)
          rw [grp.2.2,show v%members h=n by omega] at e
          exact Or.inr ⟨rfl,e.symm⟩
theorem frontierSkip (C : Cover) (g h n : Nat) (missing : width h≤baseIndex g h+n) :
    ∀ u v,frontier C g h n u v ↔ frontier C g h (n+1) u v := by
  intro u v
  unfold frontier
  apply or_congr_right
  constructor
  · rintro ⟨grp,prev|⟨equal,lt⟩⟩
    · exact ⟨grp,Or.inl prev⟩
    · exact ⟨grp,Or.inr ⟨equal,by omega⟩⟩
  · rintro ⟨grp,prev|⟨equal,lt⟩⟩
    · exact ⟨grp,Or.inl prev⟩
    · subst u
      have e:=Nat.div_add_mod v (members h)
      rw [grp.2.2] at e
      exact ⟨grp,Or.inr ⟨rfl,by have:=grp.2.1;unfold baseIndex at missing;omega⟩⟩

theorem frontierEnd (C : Cover) (g h u v : Nat) :
    frontier C g h (members h) u v ↔ frontier C g (h+1) 0 u v := by
  unfold frontier;constructor
  · rintro (c|⟨group,edge⟩);exact Or.inl c;exact Or.inr ⟨group,Or.inl (by rcases edge with h|⟨h,_⟩ <;> omega)⟩
  · rintro (c|⟨group,edge⟩);exact Or.inl c
    by_cases e:u=h
    · subst u;exact Or.inr ⟨group,Or.inr ⟨rfl,Nat.mod_lt _ (sizePositive group.1)⟩⟩
    · exact Or.inr ⟨group,Or.inl (by rcases edge with lt|⟨_,lt⟩ <;> omega)⟩

theorem finishGroup (xs : List Index) (i : Index) (u v : Nat) :
    frontier (seenList xs) (i.val/54) 3 0 u v ↔ seenList (xs++[i]) u v := by
  simp only [seenList,frontier,List.mem_append,List.mem_singleton]
  constructor
  · rintro (⟨j,mem,grp⟩|⟨grp,_⟩)
    · exact ⟨j,Or.inl mem,grp⟩
    · exact ⟨i,Or.inr rfl,grp⟩
  · rintro ⟨j,mem|rfl,grp⟩
    · exact Or.inl ⟨j,mem,grp⟩
    · exact Or.inr ⟨grp,Or.inl grp.1⟩


def source (h i : Nat) := if h=0 then RungA.finalRowAddress i else base (h-1)+96*i
def groupSize (h : Nat) := members h
theorem dense (h : Nat) (lo : h<3) (j : Nat) : locate h j=base h+32*j := by
  simp [locate,rawSlot,radix,show h<6 by omega];omega

end CommitGolfCandidate.S16.Open
