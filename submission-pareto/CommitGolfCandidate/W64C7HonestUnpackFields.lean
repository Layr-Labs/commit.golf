import CommitGolfCandidate.W64C7HonestUnpackBands
import CommitGolfCandidate.W64C7OpeningLaw

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckBits (natOfBits MEM_CAP)
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)
open CommitGolfCandidate.W64C7.OpenLaw (c7RecPrefixPhys)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def sibling (heap : Nat → BitVec 256) (pos : Index) (j : Nat) :=
  heap (((4194304 + pos.val / 4) / 2 ^ j) ^^^ 1)

def quartSlot (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (s : Nat) :=
  if s == pos.val % 4 then heap (4194304 + pos.val / 4) else leafAt leaves (4 * (pos.val / 4) + s)

def body (x : Nat → BitVec 256) (j : Nat) := bytesOf192 ((x j).extractLsb' 0 192)

def bodyOffset (j : Nat) := if j = 2 then 48 else if j < 6 then 200 + 24 * (j - 3) else 296 + 24 * (j - 6)

structure Fields (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (salt : BitVec 128)
    (bs : List Byte) : Prop where
  nonce : Window bs 0 (saltBytes salt)
  first : Window bs 16 (digestBytes (sibling heap pos 1))
  slot : ∀ k, k < 4 → Window bs (72 + 32 * k) (digestBytes (quartSlot leaves heap pos k))
  low : ∀ j, 2 ≤ j → j < 14 → Window bs (bodyOffset j) (body (sibling heap pos) j)
  packed : Window bs 272 (bytesOf192 (tails (sibling heap pos)))

theorem fields (leaves : DigestTape) (heap : Nat → BitVec 256) (pos : Index) (salt : BitVec 128) :
    Fields leaves heap pos salt (c7RecPrefixPhys leaves heap pos salt) := by
  let x := sibling heap pos
  let q := fun k => digestBytes (quartSlot leaves heap pos k)
  let a := fun j => body x (3+j)
  let b := fun j => body x (6+j)
  let f1 := saltBytes salt
  let f2 := f1 ++ digestBytes (x 1)
  let f3 := f2 ++ body x 2
  let f4 := f3 ++ (List.range 4).flatMap q
  let f5 := f4 ++ (List.range 3).flatMap a
  let f6 := f5 ++ bytesOf192 (tails x)
  have heq : c7RecPrefixPhys leaves heap pos salt = f6 ++ (List.range 8).flatMap b := by
    have hq : (fun s => if s == pos.val % 4 then digestBytes (heap (4194304 + pos.val / 4))
                  else digestBytes (leafAt leaves (4 * (pos.val / 4) + s))) = q := by
      funext s
      unfold q quartSlot
      split <;> rfl
    unfold c7RecPrefixPhys
    dsimp only
    rw [hq]
    rfl
  have hq : ∀ k, (q k).length = 32 := fun _ => List.length_ofFn
  have ha : ∀ j, (a j).length = 24 := fun _ => by simp only [a, body, bytesOf192, List.length_map, List.length_range]
  have hb : ∀ j, (b j).length = 24 := fun _ => by simp only [b, body, bytesOf192, List.length_map, List.length_range]
  have h1 : f1.length = 16 := List.length_ofFn
  have h2 : f2.length = 48 := by simp only [f2, List.length_append, h1, digestBytes, List.length_ofFn]
  have h3 : f3.length = 72 := by simp only [f3, List.length_append, h2, body, bytesOf192, List.length_map, List.length_range]
  have h4 : f4.length = 200 := by simp only [f4, List.length_append, h3, length_flatMap _ _ 32 hq, List.length_range]
  have h5 : f5.length = 272 := by simp only [f5, List.length_append, h4, length_flatMap _ _ 24 ha, List.length_range]
  have h6 : f6.length = 296 := by simp only [f6, List.length_append, h5, bytesOf192, List.length_map, List.length_range]
  rw [heq]
  constructor
  · unfold f6 f5 f4 f3 f2
    repeat' apply Window.right
    exact Window.self _
  · have h := (Window.self (digestBytes (x 1))).left f1
    rw [h1] at h
    unfold f6 f5 f4 f3
    iterate 5 apply Window.right
    exact h
  · intro k hk
    have h := (Window.fixed (List.range 4) q k 32 (by simpa using hk) hq).left f3
    rw [h3, List.getElem_range] at h
    unfold f6 f5
    iterate 3 apply Window.right
    exact h
  · intro j lo hi
    by_cases h2' : j = 2
    · subst j
      have h := (Window.self (body x 2)).left f2
      rw [h2] at h
      unfold f6 f5 f4
      iterate 4 apply Window.right
      exact h
    by_cases h6' : j < 6
    · have h := (Window.fixed (List.range 3) a (j-3) 24 (by rw [List.length_range]; omega) ha).left f4
      rw [h4, List.getElem_range] at h
      dsimp only [a] at h
      rw [show 3 + (j - 3) = j by omega] at h
      rw [bodyOffset, ite_eq_right h2', ite_eq_left h6']
      unfold f6
      exact (h.right _).right _
    · have h := (Window.fixed (List.range 8) b (j-6) 24 (by rw [List.length_range]; omega) hb).left f6
      rw [h6, List.getElem_range] at h
      dsimp only [b] at h
      rw [show 6 + (j - 6) = j by omega] at h
      rw [bodyOffset, ite_eq_right h2', ite_eq_right h6']
      exact h
  · have h := (Window.self (bytesOf192 (tails x))).left f5
    rw [h5] at h
    exact h.right _

end CommitGolfCandidate.W64C7.HonestUnpack
