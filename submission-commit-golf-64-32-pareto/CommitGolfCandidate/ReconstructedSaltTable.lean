import CommitGolfCandidate.HidingSalts
import CommitGolfCandidate.ReconstructedHidingTranscript

/-! # The salt table

The commitment draws its private randomness with ONE `RANDOM` request of 2^28 bytes written at
byte address `8*base = 5,637,148,400` (trapdoor offset 1,342,176,976): a 16-byte slot per leaf.
Leaf `i` uses the low 120 bits of slot `i` as its salt; the opener reads the same slot from the
trapdoor. The table replaces 9f1819fe's keyed permutation generator (`Generator.Key`), so the
salts are exactly independent and uniform: no generator term appears in the hiding bound. -/

namespace CommitGolfCandidate.Reconstruction.SaltTable
open CommitGolf OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype (Memory)
local instance tableDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- First word of the table (`T = 8*base` is 16-aligned). -/
abbrev base : Nat := 704643550
/-- Bytes drawn by the single RANDOM request. -/
abbrev bytes : Nat := 268435456

/-- One 128-bit slot per leaf. -/
abbrev Key := Fin LENGTH → BitVec 128

/-- The table as the RANDOM request writes it: slot `i` is bits `[128 i, 128 i + 128)`. -/
def ofDraw (r : BitVec (128*LENGTH)) : Key := splitBlocks 128 LENGTH r

/-- The 120-bit salt of leaf `i`. -/
def salt (k : Key) (i : Index) : BitVec 120 := (k i).setWidth 120

def salts (k : Key) : HidingTape.PrivateSalts := fun i => salt k i

/-- The complete 128-bit salt tape seen by the shared transcript builder (top byte zero). -/
def tape (k : Key) : CompleteSaltTape := HidingTape.widenTape (salts k)

def word0 (k : Key) (i : Index) : TwoPermutationPrototype.Word := (k i).extractLsb' 0 64
def word1 (k : Key) (i : Index) : TwoPermutationPrototype.Word := (k i).extractLsb' 64 64

/-- The table words in a word-indexed memory. -/
def Region (m : Memory) (k : Key) : Prop :=
  ∀ i : Index, m (base+2*i.val) = word0 k i ∧ m (base+2*i.val+1) = word1 k i

theorem tape_eq (k : Key) (i : Index) : tape k i = (salt k i).setWidth 128 := rfl

/-- The table lies strictly inside the trapdoor, above every tree cell and below the index buffer. -/
theorem bounds : 4294971424 ≤ 8*base ∧ 8*base + bytes ≤ 5905584160 := by decide

noncomputable instance keys : SampleableType Key := by classical exact SampleableType.ofFintype _
noncomputable local instance privateSalts : SampleableType HidingTape.PrivateSalts :=
  by classical exact SampleableType.ofFintype _

/-- The RANDOM bytes are exactly a uniform table. -/
theorem draw_uniform {α : Type} (next : Key → ProbComp α) :
    𝒟[($ᵗ BitVec (128*LENGTH)) >>= fun r => next (ofDraw r)] = 𝒟[($ᵗ Key) >>= next] := by
  have bij : Function.Bijective ofDraw := split_blocks_bijective 128 LENGTH (by decide)
  rw [← bind_map_left]
  exact ((SampleableType.map_uniformSample_evalDistEq_of_bijective (β := Key) bij).bind_left next).evalDist_eq

/-- The top byte of every slot: the part of the table that no salt uses. -/
abbrev Tops := Index → BitVec 8
noncomputable local instance topsSampler : SampleableType Tops :=
  by classical exact SampleableType.ofFintype _

def tops (k : Key) : Tops := fun i => (k i).extractLsb' 120 8

private theorem split_top_bijective {ι : Type} [Fintype ι] [DecidableEq ι] :
    Function.Bijective (fun k : ι → BitVec 128 =>
      ((fun i => (k i).setWidth 120 : ι → BitVec 120), (fun i => (k i).extractLsb' 120 8 : ι → BitVec 8))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro k k' same
    have low := congrArg Prod.fst same
    have high := congrArg Prod.snd same
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    by_cases h : n < 120
    · have e := congrArg (fun v : BitVec 120 => v.getLsbD n) (congrFun low i)
      simpa only [BitVec.getLsbD_setWidth, h, decide_true, Bool.true_and] using e
    · have e := congrArg (fun v : BitVec 8 => v.getLsbD (n-120)) (congrFun high i)
      have small : n-120 < 8 := by omega
      have back : 120+(n-120) = n := by omega
      simpa only [BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and, back] using e
  · have card (n : Nat) : Fintype.card (BitVec n) = 2^n := by
      simp
    simp only [Fintype.card_prod, Fintype.card_fun, card]
    rw [← mul_pow]
    norm_num

/-- Dropping the top byte of every slot of a uniform table gives uniform independent 120-bit salts. -/
theorem salts_uniform {α : Type} (next : HidingTape.PrivateSalts → ProbComp α) :
    𝒟[($ᵗ Key) >>= fun k => next (salts k)] = 𝒟[($ᵗ HidingTape.PrivateSalts) >>= next] := by
  have bij : Function.Bijective (fun k : Key => (salts k, tops k)) := split_top_bijective (ι := Index)
  calc 𝒟[($ᵗ Key) >>= fun k => next (salts k)]
      = 𝒟[((fun k : Key => (salts k, tops k)) <$> ($ᵗ Key)) >>= fun p => next p.1] := by
        rw [bind_map_left]
    _ = 𝒟[($ᵗ (HidingTape.PrivateSalts × Tops)) >>= fun p => next p.1] :=
        ((SampleableType.map_uniformSample_evalDistEq_of_bijective bij).bind_left _).evalDist_eq
    _ = 𝒟[($ᵗ HidingTape.PrivateSalts) >>= next] :=
        SampleableType.evalDist_uniformSample_prod_bind_fst next

end CommitGolfCandidate.Reconstruction.SaltTable
