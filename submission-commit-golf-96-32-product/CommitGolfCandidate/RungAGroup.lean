import CommitGolfCandidate.RungAMemory
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (levelCount nodeAddress rowAddress unusedSlotAddr)
def sizeAt (h : Nat) := if h=0 then 96 else 2^(6-h)
def baseIndex (group h : Nat) := sizeAt h*group
def inGroup (group h j : Nat) := h<6 ∧ j<levelCount h ∧ j/sizeAt h=group
def frontier (C : Cover) (g h n : Nat) : Cover := fun u v=>C u v ∨ inGroup g u v ∧ (u<h ∨ u=h ∧ v%sizeAt u<n)
theorem sizePositive {h : Nat} (bh : h<6) : 0<sizeAt h:=by interval_cases h <;> decide
theorem frontierZero (C : Cover) (g h j : Nat) : C h j ↔ frontier C g 0 0 h j := by simp [frontier]
theorem frontierValidStep (C : Cover) (g h n : Nat) (bh : h<6) (bn : n<sizeAt h) (real : baseIndex g h+n<levelCount h) :
    ∀ u v, Cell (frontier C g h n) h (baseIndex g h+n) u v ↔ frontier C g h (n+1) u v := by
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
        by_cases done:v%sizeAt h<n
        · exact Or.inl (Or.inr ⟨grp,Or.inr ⟨rfl,done⟩⟩)
        · have e:=Nat.div_add_mod v (sizeAt h)
          rw [grp.2.2,show v%sizeAt h=n by omega] at e
          exact Or.inr ⟨rfl,e.symm⟩
theorem frontierSkip (C : Cover) (g h n : Nat) (missing : levelCount h≤baseIndex g h+n) :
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
      have e:=Nat.div_add_mod v (sizeAt h)
      rw [grp.2.2] at e
      exact ⟨grp,Or.inr ⟨rfl,by have:=grp.2.1;unfold baseIndex at missing;omega⟩⟩

theorem frontierEnd (C : Cover) (g h u v : Nat) :
    frontier C g h (sizeAt h) u v ↔ frontier C g (h+1) 0 u v := by
  unfold frontier;constructor
  · rintro (c|⟨group,edge⟩);exact Or.inl c;exact Or.inr ⟨group,Or.inl (by rcases edge with h|⟨h,_⟩ <;> omega)⟩
  · rintro (c|⟨group,edge⟩);exact Or.inl c
    by_cases e:u=h
    · subst u;exact Or.inr ⟨group,Or.inr ⟨rfl,Nat.mod_lt _ (sizePositive group.1)⟩⟩
    · exact Or.inr ⟨group,Or.inl (by rcases edge with lt|⟨_,lt⟩ <;> omega)⟩

end CommitGolfCandidate.RungA
