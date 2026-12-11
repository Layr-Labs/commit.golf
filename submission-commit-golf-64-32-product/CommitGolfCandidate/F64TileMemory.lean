import CommitGolfCandidate.C3PCommitMeaning2

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
set_option Elab.async false
set_option autoImplicit false

abbrev Regions := Nat → Nat → Nat → Prop
abbrev Updates := Nat → Nat → Memory → Memory

structure TileWords (r : Regions) (update : Updates) (k : Nat) (before after_ : Memory) : Prop where
  inside : ∀ p < 1024, ∀ w, r k p w → after_ w = update k p before w
  outside : ∀ w < 2^33, (∀ p < 1024, ¬ r k p w) → after_ w = before w

structure PrefixWords (r : Regions) (update : Updates) (k : Nat) (before after_ : Memory) : Prop where
  inside : ∀ j < k, ∀ p < 1024, ∀ w, r j p w → after_ w = update j p before w
  outside : ∀ w < 2^33, (∀ j < k, ∀ p < 1024, ¬ r j p w) → after_ w = before w

structure TileDomain (r : Regions) : Prop where
  bound : ∀ k < 4, ∀ p < 1024, ∀ w, r k p w → w < 2^33
  unique : ∀ j < 4, ∀ k < 4, ∀ p < 1024, ∀ q < 1024, ∀ w, r j p w → r k q w → j = k

theorem fourTileWords (r : Regions) (f : Updates) (a b c d e : Memory)
    (dom : TileDomain r)
    (loc : ∀ k p M N, AgreeOn (r k p) M N → AgreeOn (r k p) (f k p M) (f k p N))
    (t0 : TileWords r f 0 a b) (t1 : TileWords r f 1 b c)
    (t2 : TileWords r f 2 c d) (t3 : TileWords r f 3 d e) : PrefixWords r f 4 a e := by
  have empty : PrefixWords r f 0 a a := ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ _ => rfl⟩
  have next {n : Nat} (hn : n < 4) {u v : Memory} (prefixWords : PrefixWords r f n a u)
      (tile : TileWords r f n u v) : PrefixWords r f (n+1) a v := by
    constructor
    · intro k hk p hp w hw
      by_cases current : k = n
      · subst k
        refine (tile.inside p hp w hw).trans (loc n p u a ?_ w hw)
        intro z hz
        refine prefixWords.outside z (dom.bound n hn p hp z hz) ?_
        intro j hj q hq h
        have eq := dom.unique j (by omega) n hn q hq p hp z h hz
        omega
      · refine (tile.outside w (dom.bound k (by omega) p hp w hw) ?_).trans (prefixWords.inside k (by omega) p hp w hw)
        intro q hq h
        exact current (dom.unique k (by omega) n hn p hp q hq w hw h)
    · intro w hw out
      exact (tile.outside w hw (out n (Nat.lt_succ_self _))).trans
        (prefixWords.outside w hw (fun j hj => out j (by omega)))
  exact next (by decide : 3<4) (next (by decide : 2<4)
    (next (by decide : 1<4) (next (by decide : 0<4) empty t0) t1) t2) t3

def msgRegion (m k p w : Nat) : Prop := msgR (E0 (4*m+k) + 64*p) w
def replyRegion (m k p w : Nat) : Prop :=
  pairR (E0 (4*m+k) + 64*p) (D0 (4*m+k) + 50*p) w

theorem messageDomain (m : Nat) (hm : m<2048) : TileDomain (msgRegion m) := by
  constructor
  · intro k hk p hp w hw; unfold msgRegion msgR E0 at hw; omega
  · intro j hj k hk p hp q hq w h1 h2; unfold msgRegion msgR E0 at h1 h2; omega

theorem replyDomain (m : Nat) (hm : m<2048) : TileDomain (replyRegion m) := by
  constructor
  · intro k hk p hp w hw; unfold replyRegion pairR msgR E0 D0 replyW at hw; omega
  · intro j hj k hk p hp q hq w h1 h2
    unfold replyRegion pairR msgR E0 D0 replyW at h1 h2; omega

theorem tileSource {r : Regions} {f : Updates} {k : Nat} {before after_ prior : Memory}
    (h : TileWords r f k before after_) (eq : before = prior) : TileWords r f k prior after_ := eq ▸ h

theorem changeEnds {r : Regions} {f : Updates} {n : Nat} {a b a' b' : Memory}
    (h : PrefixWords r f n a b) (initial : a = a') (final_ : b = b') : PrefixWords r f n a' b' :=
  final_ ▸ (initial ▸ h)

theorem viewPC (s : MachineState) (pc : Word) : memoryView (s.setPC pc) = memoryView s :=
  TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr rfl

theorem viewReg (s : MachineState) (r : Reg) (v : Word) : memoryView (s.setReg r v) = memoryView s := by
  cases r <;> rfl

theorem regPC (s : MachineState) (pc : Word) (r : Reg) : (s.setPC pc).getReg r = s.getReg r := by
  cases r <;> rfl

end CommitGolfCandidate.F64.BFirstPairs
