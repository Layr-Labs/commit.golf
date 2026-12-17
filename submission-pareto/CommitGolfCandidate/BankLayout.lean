import CommitGolf.Programs

/-! Address tables for the seven group sources. The first 5,369 rows carry the high
part and a base, the next 3,125 rows carry the remaining contributions. -/
namespace TwoPermutationPrototype.Banks
open CommitGolf CommitGolf.Riscv

def base : Nat → Nat
 | 0 => 4294975520
 | 1 => 5529784352
 | 2 => 5776752672
 | 3 => 5826150432
 | 4 => 5836034080
 | 5 => 5838016544
 | 6 => 5838417952
 | _ => 0

def upper (q k : Nat) := base k + 368 * ((q * 3125) / 5^(k+1))
def lower (r k : Nat) := 368 * (r / 5^(k+1))

def cell (w : Nat) : Nat :=
  if w < 42952 then
    if w % 8 < 7 then upper (w / 8) (w % 8) else 0
  else lower ((w - 42952) / 4) ((w - 42952) % 4)

def octet (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (cell (i / 8) >>> (8 * (i % 8)))
def data : List (BitVec 8) := List.ofFn (fun i : Fin 443616 => octet i.val)
@[simp] theorem data_length : data.length = 443616 := by unfold data; exact List.length_ofFn

end TwoPermutationPrototype.Banks
