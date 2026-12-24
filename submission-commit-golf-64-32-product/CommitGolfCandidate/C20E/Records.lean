import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 3200000

theorem Loop.next {o : Oracle} {m : Message} {p : Positions} {z : CompleteSaltTape120}
    {i : {i // i ∈ p}} {xs : List {i // i ∈ p}} {done : List Nat}
    {s : MachineState} {j A Q : Nat} (adv : Advances o)
    (h : Loop o m p z (i::xs) done s j A Q) :
    ∃ t L, Reach o s t L ∧ Loop o m p z xs (c4Group i.val::done) t (j+1) (A+392) (Q+578) := by
  have lim := h.count.le.trans (card_bound p)
  have lim' := lim
  rw [List.length_cons] at lim'
  have src := h.incoming.index 0 (by simp)
  have msg := h.incoming.value 0 (by simp)
  simp only [Nat.add_zero,List.getElem_cons_zero] at src msg
  have dec := h.dec
  rw [records,List.flatMap_cons,List.append_assoc] at dec
  obtain ⟨u,L,r,a⟩ := record o m z i.val (show At 4398 s by simpa using h.pc)
    h.x18 h.x14 h.common.x15 h.common.x22 h.common.x23 h.common.x5 src
    (by unfold ix;omega) (by unfold ix;omega) (by unfold valptr;omega)
    (by unfold valptr;omega) (by unfold valptr proofBase;omega) msg dec
  have bound : ∀ n ∈ done, 512 ≤ n ∧ n < 1024 :=
    fun n hn => group_range p n ((h.cover n).mpr (.inl hn))
  have gn := group_range p (c4Group i.val) ((h.cover _).mpr (.inr ⟨i,by simp,rfl⟩))
  have early (x : Nat) (lo : 512 ≤ x) (scr : x < 4096 ∨ 4304 ≤ x) (hi : x < 4294971424) :
      u.getByte (bv x) = s.getByte (bv x) :=
    byte_move (by omega) (a.mem _ (by omega) (by omega) (by omega) (by omega) (.inl (by unfold valptr;omega)))
  have su := h.saved.move (t := u) bound fun x lo scr hi => early x lo scr (by omega)
  obtain ⟨v,rv,b⟩ := save o i.val a.pc a.x19
    ((a.regs _ (by unfold Unchanged Kept;decide)).trans h.common.x9) a.x26 a.group su
  have sv := b.saved a.group gn.1 gn.2 su bound
  have same (q : Reg) (k : Unchanged q) (e : q ≠ .x28) : v.getReg q = s.getReg q := by
    obtain ⟨h1,h2,_,_,_,_,_,_,_,h26,h27⟩ := k.1
    exact (b.regs _ h1 h2 h27 e).trans (a.regs _ k)
  obtain ⟨t,rt,pc',x14,x18,x16,G,M,B⟩ := adv b.pc
    ((same _ (by unfold Unchanged Kept;decide) (by decide)).trans h.x14)
    ((same _ (by unfold Unchanged Kept;decide) (by decide)).trans h.x18)
    ((same _ (by unfold Unchanged Kept;decide) (by decide)).trans h.x16)
    (by simp) (by rw [List.length_cons];omega)
  have e (x : Nat) (lo : 1024 ≤ x) (scr : x < 4096 ∨ 4304 ≤ x) (hi : x < 4294971424)
      (far : x < 32768 ∨ 49152 ≤ x) : t.getByte (bv x) = s.getByte (bv x) := by
    rw [B,b.other _ (by omega) (by omega) (by unfold addr;omega)]
    exact early _ (by omega) scr hi
  have large (x : Nat) (al : x%8=0) (lo : 49152 ≤ x) (hi : x+8 ≤ W64) :
      t.getMem (bv x) = u.getMem (bv x) := by
    rw [M]
    exact word_congr al hi fun l hl =>
      b.other _ (by omega) (by omega) (by unfold addr;omega)
  have regs (q : Reg) (k : Unchanged q) (e : q ≠ .x28) (l : q ≠ .x14)
      (m : q ≠ .x18) (n : q ≠ .x16) := (G _ l m n).trans (same q k e)
  refine ⟨t,_,(r.trans rv).trans rt,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using pc'
  · rw [regs] <;> first | exact h.common.x8 | decide | unfold Unchanged Kept;decide
  · rw [regs] <;> first | exact h.common.x9 | decide | unfold Unchanged Kept;decide
  · rw [regs] <;> first | exact h.common.x5 | decide | unfold Unchanged Kept;decide
  · rw [G,b.regs] <;> first | exact a.x15 | decide
  · rw [G,b.regs] <;> first | exact a.x22 | decide
  · rw [G,b.regs] <;> first | exact a.x23 | decide
  · rw [x14,show valptr (j+1) = valptr j+256 by unfold valptr;omega]
  · rw [x18,show ix (j+1) = ix j+8 by unfold ix;omega]
  · simpa using x16
  · rw [regs] <;> first | exact h.x20 | decide | unfold Unchanged Kept;decide
  · rw [regs] <;> first | exact h.x21 | decide | unfold Unchanged Kept;decide
  · exact queue_frame h.queue le_rfl (by have := front_limit p;omega) rfl
      fun x lo hi => e x (by omega) (Or.inr (by omega)) (by omega) (.inl (by omega))
  · exact a.dec.move fun x al hi lo => large _ al (by unfold proofBase at lo;omega) hi
  · exact h.lock.move (fun x lo hi => e x lo (Or.inl (by omega)) (by omega) (.inl (by omega)))
      fun x lo hi => e x (by omega) (Or.inr (by omega)) hi (.inr (by omega))
  · apply h.incoming.tail lim
    intro x al lo hi outside
    have hb : x+8 ≤ W64 := by unfold proofBase at hi;omega
    exact (large x al lo hb).trans (a.mem x al hb (by omega) (Or.inr (by omega)) outside)
  · have eq := h.count;rw [List.length_cons] at eq;omega
  · apply sv.move _ (fun _ _ _ _ => B _)
    intro n hn;rcases List.mem_cons.mp hn with rfl|hn
    · exact gn
    · exact bound n hn
  · intro n;rw [h.cover];simp only [List.mem_cons]
    grind
  · intro _
    have pm (x : Nat) (al : x%8=0) (hx : x < 328) : t.getMem (bv x) = u.getMem (bv x) := by
      rw [M]
      exact word_congr al (by omega) fun l hl =>
        b.other _ (by omega) (by omega) (by unfold addr;omega)
    exact ⟨by rw [pm 160 (by decide) (by decide)]; exact a.pad.1,
      by rw [pm 168 (by decide) (by decide)]; exact a.pad.2.1,
      by rw [pm 176 (by decide) (by decide)]; exact a.pad.2.2.1,
      by rw [pm 184 (by decide) (by decide)]; exact a.pad.2.2.2⟩

theorem records_run {o : Oracle} {m : Message} {p : Positions} {z : CompleteSaltTape120}
    {xs : List {i // i ∈ p}} {done : List Nat} {s : MachineState} {j A Q : Nat}
    (adv : Advances o) (pos : 0 < p.card) (h : Loop o m p z xs done s j A Q) :
    ∃ t L a q, Reach o s t L ∧ Bordered t (tree o m z) p a q 8192 (frontier p) := by
  induction xs generalizing s j A Q done with
  | nil => exact ⟨s,[],A,Q,.refl s,h.empty pos⟩
  | cons i xs ih =>
    obtain ⟨u,L,r,v⟩ := h.next adv
    obtain ⟨t,_,a,q,r',b⟩ := ih v
    exact ⟨t,_,a,q,r.trans r',b⟩

end C20E
