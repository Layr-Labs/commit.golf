import CommitGolfCandidate.S16Model
namespace CommitGolfCandidate.S16
open CommitGolf
open Late (Levels SaltTape Digest)
set_option Elab.async false
private theorem flatLength {α β : Type} (xs : List α) (f : α→List β) (k : Nat) (len : ∀ a,(f a).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.add_mul,Nat.one_mul];omega
def descriptors (batch : Bool) : List (Nat×Nat) :=
  (List.range (if batch then cap else top)).flatMap fun h=>(List.range (radix h-1)).map fun n=>(h,n)
theorem record_form (t : Levels) (s : SaltTape) (i : Index) (b : Bool) :
    record t s i b=Late.bytes (n:=24) (s i) ++
      (descriptors b).flatMap (fun f=>Late.bytes (n:=32) (peer t i f.1 f.2)) := by
  simp only [record,descriptors,List.flatMap_assoc,List.flatMap_map,Function.comp_def]
theorem record_size (t : Levels) (s : SaltTape) (i : Index) (b : Bool) :
    (record t s i b).length=if b then 600 else 888 := by
  rw [record_form,List.length_append,flatLength (descriptors b) (fun f=>Late.bytes (n:=32) (peer t i f.1 f.2)) 32 (fun _=>List.length_ofFn)]
  rw [show (Late.bytes (n:=24) (s i)).length=24 from List.length_ofFn];cases b <;> decide
theorem opening_size (t : Levels) (s : SaltTape) (ps : Positions) :
    (opening t s ps).length=if ps.card=BATCH then 82560 else ps.card*888 := by
  unfold opening;split
  · rename_i hit
    rw [List.length_append,flatLength _ _ 600 (fun i=>record_size t s i true),
      flatLength (List.range 180) (fun j=>Late.bytes (n:=32) (slot t (ps.sort (·≤·)) j)) 32 (fun _=>List.length_ofFn),List.length_range,Finset.length_sort,hit]
    rfl
  · rename_i miss
    rw [flatLength _ _ 888 (fun i=>record_size t s i false),Finset.length_sort]
end CommitGolfCandidate.S16
