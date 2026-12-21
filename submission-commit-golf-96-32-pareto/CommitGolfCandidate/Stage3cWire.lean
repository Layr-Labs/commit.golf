import CommitGolfCandidate.Stage3cAuth
import CommitGolfCandidate.Stage3cReadWindow
import CommitGolf.Artifact
set_option Elab.async false
namespace CommitGolfCandidate.Pw
open CommitGolf CommitGolf.Riscv
open Late (Digest Salt)
open Chained.BinaryMachine.Reader (window)
def recordIndex (p : Positions) (r : Nat) : Index := (p.sort (·≤·))[r]?.getD ⟨0,by decide⟩
def recordValue (i : CheckInput) (r : Nat) : Entry :=
  ((i.positions.attach.sort (fun x y=>x.val≤y.val))[r]?.map i.values).getD 0

def atProof (i : CheckInput) (off n : Nat) := readBuffer (Artifact.submission.initialState .check i) (13421772800+off) n
/-- An ordinary record is the 24-byte salt and one 32-byte sibling per level: 792 bytes. -/
def plainView (i : CheckInput) : Auth.View where
  idx:=recordIndex i.positions
  entry:=recordValue i
  salt r:=atProof i (792*r) 24
  peers r h:=(atProof i (792*r+24+32*h) 32,0)
  slot _:=0
def layerBits (h : Nat) := 152+((List.range h).map bits).sum
def packedInput (i : CheckInput) := (atProof i 0 66432).toNat
/-- A batch proof is 128 records of 3,714 bits (the low 152 salt bits, then the fifteen siblings
below the cap; the salt's 32-bit tag is recomputed from the record's index)
followed by 256 slots of 232 bits. All 542,720 bits are transmitted. -/
def batchView (i : CheckInput) : Auth.View :=
  let v:=packedInput i
  { idx:=recordIndex i.positions
    entry:=recordValue i
    salt:=fun r=>Late.tagPad ((recordIndex i.positions r).val/2) ++ BitVec.ofNat 152 (window v (3688*r) 152)
    peers:=fun r h=>(BitVec.ofNat 256 (window v (3688*r+layerBits h) (bits h)),0)
    slot:=fun j=>BitVec.ofNat 256 (window v (472064+232*j) 232) }
/-- Honest salt tapes carry, in the top 32 bits of each salt, the public tag of its pair. -/
def Tagged (s : Late.SaltTape) : Prop := ∀ i : Index, s i = Late.tagPad (i.val/2) ++ (s i).extractLsb' 0 152
def wireBits := 8*66432
def batchFields (t : Late.Levels) (s : Late.SaltTape) (xs : List Index) :=
  xs.flatMap (Chained.Binary.recordFields t s)++(List.range 256).map (Chained.Binary.slot t xs)
def wireValid (H : Compression) (i : CheckInput) : Prop :=
  if i.positions.card=BATCH then i.proof.length=66432 ∧ Auth.BatchValid H (batchView i) i.commitment else
    i.proof.length=i.positions.card*792 ∧ ∀ r < i.positions.card,
      Auth.recordAt H (plainView i) r 24 ((plainView i).peers r)=i.commitment
theorem layer_bits : ∀ h : Fin 16,layerBits h.val=([152,408,648,886,1124,1362,1596,1830,2064,2296,2528,2760,2992,3224,3456,3688] : List Nat)[h.val]! := by
  decide +kernel
theorem selected (input : CheckInput) (i : Index) (mem : i ∈ input.positions) :
    ∃ r < input.positions.card, recordIndex input.positions r = i ∧ recordValue input r = input.values ⟨i,mem⟩ := by
  let ps := input.positions
  let xs := ps.attach.sort (fun a b => a.val ≤ b.val)
  have mapped : xs.map Subtype.val = ps.sort (· ≤ ·) := by
    have law := Finset.map_sort (r := fun i j : {i // i ∈ ps} => i.val ≤ j.val)
      (r' := fun i j : Index => i ≤ j) (f := Function.Embedding.subtype (· ∈ ps))
      (s := ps.attach) (by intro a _ b _; rfl)
    simpa only [Finset.attach_map_val, Function.Embedding.coe_subtype] using law
  have present : (⟨i,mem⟩ : {x // x ∈ ps}) ∈ xs := by simp [xs]
  obtain ⟨r,hr,atIndex⟩ := List.getElem_of_mem present
  have hit : xs[r]? = some ⟨i,mem⟩ := (List.getElem?_eq_getElem hr).trans (congrArg some atIndex)
  refine ⟨r, by simpa only [xs, Finset.length_sort, Finset.card_attach] using hr, ?_, ?_⟩
  · change ((ps.sort (· ≤ ·))[r]?.getD _) = _
    rw [← mapped, List.getElem?_map, hit]; rfl
  · change ((xs[r]?).map input.values).getD _ = _
    rw [hit]; rfl

end CommitGolfCandidate.Pw
