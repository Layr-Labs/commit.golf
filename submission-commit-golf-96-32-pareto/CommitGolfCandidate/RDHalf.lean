import CommitGolfCandidate.RungAMemory
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open RungA (Cover Cell)
open Late (levelCount nodeAddress rowAddress unusedSlotAddr)
def halfSize (h : Nat) := if h=0 then 48 else 2^(5-h)
def halfBase (group h : Nat) := halfSize h*group
def inHalf (group h j : Nat) := h<5 ∧ j<levelCount h ∧ j/halfSize h=group
def halfFront (C : Cover) (g h n : Nat) : Cover := fun u v=>C u v ∨ inHalf g u v ∧ (u<h ∨ u=h ∧ v%halfSize u<n)
theorem halfPositive {h : Nat} (bh : h<5) : 0<halfSize h:=by interval_cases h <;> decide
theorem halfZero (C : Cover) (g h j : Nat) : C h j ↔ halfFront C g 0 0 h j := by simp [halfFront]
theorem halfValidStep (C : Cover) (g h n : Nat) (bh : h<5) (bn : n<halfSize h) (real : halfBase g h+n<levelCount h) :
    ∀ u v, Cell (halfFront C g h n) h (halfBase g h+n) u v ↔ halfFront C g h (n+1) u v := by
  intro u v
  have pos:=halfPositive bh
  constructor
  · rintro (before|⟨rfl,rfl⟩)
    · rcases before with old|⟨grp,edge⟩
      · exact Or.inl old
      · exact Or.inr ⟨grp,by rcases edge with prev|⟨rfl,lt⟩;exact Or.inl prev;exact Or.inr ⟨rfl,by omega⟩⟩
    · refine Or.inr ⟨⟨bh,real,?_⟩,Or.inr ⟨rfl,?_⟩⟩ <;> unfold halfBase
      · rw [Nat.mul_add_div pos,Nat.div_eq_of_lt bn,Nat.add_zero]
      · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bn];omega
  · rintro (old|⟨grp,edge⟩)
    · exact Or.inl (Or.inl old)
    · rcases edge with prev|⟨equal,lt⟩
      · exact Or.inl (Or.inr ⟨grp,Or.inl prev⟩)
      · subst u
        by_cases done:v%halfSize h<n
        · exact Or.inl (Or.inr ⟨grp,Or.inr ⟨rfl,done⟩⟩)
        · have e:=Nat.div_add_mod v (halfSize h)
          rw [grp.2.2,show v%halfSize h=n by omega] at e
          exact Or.inr ⟨rfl,e.symm⟩
theorem halfSkip (C : Cover) (g h n : Nat) (missing : levelCount h≤halfBase g h+n) :
    ∀ u v,halfFront C g h n u v ↔ halfFront C g h (n+1) u v := by
  intro u v
  unfold halfFront
  apply or_congr_right
  constructor
  · rintro ⟨grp,prev|⟨equal,lt⟩⟩
    · exact ⟨grp,Or.inl prev⟩
    · exact ⟨grp,Or.inr ⟨equal,by omega⟩⟩
  · rintro ⟨grp,prev|⟨equal,lt⟩⟩
    · exact ⟨grp,Or.inl prev⟩
    · subst u
      have e:=Nat.div_add_mod v (halfSize h)
      rw [grp.2.2] at e
      exact ⟨grp,Or.inr ⟨rfl,by have:=grp.2.1;unfold halfBase at missing;omega⟩⟩

theorem halfEnd (C : Cover) (g h u v : Nat) :
    halfFront C g h (halfSize h) u v ↔ halfFront C g (h+1) 0 u v := by
  unfold halfFront;constructor
  · rintro (c|⟨group,edge⟩);exact Or.inl c;exact Or.inr ⟨group,Or.inl (by rcases edge with h|⟨h,_⟩ <;> omega)⟩
  · rintro (c|⟨group,edge⟩);exact Or.inl c
    by_cases e:u=h
    · subst u;exact Or.inr ⟨group,Or.inr ⟨rfl,Nat.mod_lt _ (halfPositive group.1)⟩⟩
    · exact Or.inr ⟨group,Or.inl (by rcases edge with lt|⟨_,lt⟩ <;> omega)⟩


end CommitGolfCandidate.RungD.Opener
