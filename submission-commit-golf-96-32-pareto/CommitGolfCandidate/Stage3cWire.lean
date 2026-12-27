import CommitGolfCandidate.Stage3cAuth
import CommitGolfCandidate.Stage3cScheme
import CommitGolfCandidate.Stage3cReadWindow
import CommitGolf.Artifact
set_option Elab.async false
macro "bvxw" : tactic => `(tactic| (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]; try split_ifs; all_goals (try (exfalso; omega)); all_goals (try simp (disch := omega) only [_root_.decide_eq_true, Bool.true_and]); all_goals (first | exact congrArg _ (by omega) | rfl)))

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
def layerBits (h : Nat) := 128+((List.range h).map bits).sum
def packedInput (i : CheckInput) := (atProof i 0 66408).toNat
/-- The tag of pair `i / 2`, rebuilt from the proof's 64-bit base tag (the raw tag of the
first opened leaf `i0`): `base + 184 * (i / 2) - 184 * (i0 / 2)` modulo 2^64. -/
def tagFor (base i i0 : Nat) : BitVec 64 :=
  BitVec.ofNat 64 base + BitVec.ofNat 64 (184*(i/2)) - BitVec.ofNat 64 (184*(i0/2))
/-- A leaf's 24-byte window from its 16 private bytes and its pair's tag: an even leaf keeps
its private bytes low and the tag high, an odd leaf the other way round. -/
def joinSalt (odd : Bool) (priv : BitVec 128) (tag : BitVec 64) : BitVec 192 :=
  if odd then priv ++ tag else tag ++ priv
/-- A batch proof is a 64-bit base tag, 128 records of 3,690 bits (a 128-bit private salt,
then the fifteen siblings below the cap), then 256 slots of 230 bits: 531,264 bits. -/
def batchView (i : CheckInput) : Auth.View :=
  let v:=packedInput i
  { idx:=recordIndex i.positions
    entry:=recordValue i
    salt:=fun r=>joinSalt ((recordIndex i.positions r).val.testBit 0)
      (BitVec.ofNat 128 (window v (64+3690*r) 128))
      (tagFor (window v 0 64) (recordIndex i.positions r).val (recordIndex i.positions 0).val)
    peers:=fun r h=>(BitVec.ofNat 256 (window v (64+3690*r+layerBits h) (bits h)),0)
    slot:=fun j=>BitVec.ofNat 256 (window v (472384+230*j) 230) }
def wireBits := 8*66408
def batchFields (t : Late.Levels) (s : Late.SaltTape) (xs : List Index) :=
  (⟨64,Chained.Binary.baseTag s xs⟩ : Chained.Binary.Field)::xs.flatMap (Chained.Binary.recordFields t s)++(List.range 256).map (Chained.Binary.slot t xs)
def wireValid (H : Compression) (i : CheckInput) : Prop :=
  if i.positions.card=BATCH then i.proof.length=66408 ∧ Auth.BatchValid H (batchView i) i.commitment else
    i.proof.length=i.positions.card*792 ∧ ∀ r < i.positions.card,
      Auth.recordAt H (plainView i) r 24 ((plainView i).peers r)=i.commitment
/-- Salt tapes the commit can draw: one offset `g`, and every leaf's window is its 16 private
bytes next to its pair's tag `g + TAG_BASE + 184 * pair`. -/
def TagShaped (s : Late.SaltTape) : Prop :=
  ∃ g : BitVec 64, ∀ i : Index, ∃ w : Late.PairCoins, s i = Late.tagSalts g (i.val/2) w (i.val.testBit 0)

theorem tag_for_shift (g : BitVec 64) (i i0 : Nat) :
    tagFor (Late.tagOf g (i0/2)).toNat i i0 = Late.tagOf g (i/2) := by
  unfold tagFor Late.tagOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize 184*(i0/2)=A
  generalize 184*(i/2)=B
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 A=a
  generalize BitVec.ofNat 64 B=b
  generalize BitVec.ofNat 64 Late.TAG_BASE=c
  rw [show g + (c + a) + b = g + (c + b) + a by ac_rfl, BitVec.add_sub_cancel]

theorem join_shaped (g : BitVec 64) (p : Nat) (w : Late.PairCoins) (odd : Bool) :
    joinSalt odd ((Late.tagSalts g p w odd).extractLsb' (if odd then 64 else 0) 128) (Late.tagOf g p) =
      Late.tagSalts g p w odd := by
  unfold joinSalt Late.tagSalts
  generalize Late.tagOf g p = t
  cases odd <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bvxw

theorem shaped_salt (s : Late.SaltTape) (shape : TagShaped s) (i i0 : Index) :
    joinSalt (i.val.testBit 0) (BitVec.ofNat 128 (Chained.Binary.privateSalt s i))
      (tagFor (Chained.Binary.tagAt s i0) i.val i0.val) = s i := by
  obtain ⟨g,hg⟩:=shape
  obtain ⟨w,hw⟩:=hg i
  obtain ⟨w0,hw0⟩:=hg i0
  have t0 : Chained.Binary.tagAt s i0=(Late.tagOf g (i0.val/2)).toNat := by
    unfold Chained.Binary.tagAt;rw [hw0];unfold Late.tagSalts
    generalize Late.tagOf g (i0.val/2)=t
    cases i0.val.testBit 0
    · simp only [Bool.false_eq_true,ite_false];congr 1;bvxw
    · simp only [ite_true];congr 1;bvxw
  have p0 : BitVec.ofNat 128 (Chained.Binary.privateSalt s i)=
      (Late.tagSalts g (i.val/2) w (i.val.testBit 0)).extractLsb' (if i.val.testBit 0 then 64 else 0) 128 := by
    unfold Chained.Binary.privateSalt;rw [hw]
    cases i.val.testBit 0 <;> simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [t0,tag_for_shift,p0,join_shaped,hw]

theorem layer_bits : ∀ h : Fin 16,layerBits h.val=([128,384,624,864,1104,1342,1580,1818,2056,2294,2530,2764,2997,3229,3460,3690] : List Nat)[h.val]! := by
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
