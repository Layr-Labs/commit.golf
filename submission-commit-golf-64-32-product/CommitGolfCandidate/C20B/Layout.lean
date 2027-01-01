import CommitGolfCandidate.C20B.Readout
import CommitGolfCandidate.C20B.Recovery

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C4 CommitGolf.C18

abbrev frontier (p : Positions) := capFrontierNodes (sortedGroups p) 1 9

theorem fields_view {o : Oracle} {m : Message} {s : CompleteSaltTape120} {r : Published}
    (ok : Matches o m s r) {p : Positions} (pos : 0 < p.card) :
    (r.1, encodeFields (fields o r.2 p)) = GradedTwoPermutation.Sampling.C18.honestView c4Builder120 o.compression (perm o) m p s := by
  rw [← sparse_view ok.2, reconstruct, ite_eq_right pos.ne',ok.1]
  rfl

theorem widths_view (g : Nat → Nat) {fs gs : Fields} (h : fs.map fieldView = gs.map fieldView) :
    widths g fs = widths g gs := by
  have e : ∀ l : Fields, widths g l = ((l.map fieldView).map (fun x => g x.1)).sum := by
    intro l; simp [widths, List.map_map, Function.comp_def, fieldView]
  rw [e fs, e gs, h]

theorem records_view {o : Oracle} {m : Message} {s : CompleteSaltTape120} {r : Published}
    (ok : Matches o m s r) {p : Positions} (xs : List {x // x ∈ p}) :
    (xs.flatMap (fun i => record (sparse r.2) o.compression (perm o) i.val)).map fieldView =
      (xs.flatMap (fun i => positionFields120 (gradedHeap o.compression (tape o.compression (perm o) m s))
        i.val (s i.val))).map fieldView := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append]
    rw [read_record ok.2 a.val, ih]

theorem fields_layout {o : Oracle} {m : Message} {s : CompleteSaltTape120} {r : Published}
    (ok : Matches o m s r) (p : Positions) :
    let fs := fields o r.2 p
    let f := (frontier p).length
    let l := leaves16 (frontier p)
    slowBase fs = origin p.card f ∧ (slowBits fs).length = tailBits p.card f l ∧
      (encodeFields fs).length = wire p.card f l := by
  let xs := p.attach.sort (fun i j => i.val ≤ j.val)
  have count : xs.length = p.card := by simp [xs]
  have a := widths_positions p (gradedHeap o.compression (tape o.compression (perm o) m s))
    (fun i => s i.val) xs
  have b := widths_frontier (nodes (sparse r.2) o.compression) (frontier p)
  have c := (node_sums (frontier p)).2.1
  have ws : widths (· / 64) (fields o r.2 p) = 49*p.card + 3*(frontier p).length ∧
      widths (· % 64) (fields o r.2 p) =
        tailBits p.card (frontier p).length (leaves16 (frontier p)) := by
    unfold fields
    simp only [widths_append]
    rw [widths_view (· / 64) (records_view ok xs),widths_view (· % 64) (records_view ok xs)]
    dsimp only at a b
    rw [a.1,b.1,a.2,b.2,count]
    unfold tailBits
    exact ⟨rfl,by omega⟩
  dsimp only
  rw [slowBase,encode_len,show (slowBits (fields o r.2 p)).length = _ from
    (sections (fields o r.2 p)).2,ws.1,ws.2]
  unfold origin proofBase wire
  exact ⟨by omega,rfl,by omega⟩

theorem actual_caps (p : Positions) : Caps (frontier p).length (leaves16 (frontier p)) := by
  have h := frontier_count_le (sortedGroups p)
  have w := frontier_rem_le (sortedGroups p)
  have wt := node_sums (frontier p)
  unfold frontier at *
  constructor <;> omega

theorem initial_streams {s : MachineState} {k f l : Nat}
    (h : LiveAt (8*k) k f l 0 s 4848615424) (zero : s.getReg .x24 = 0) :
    Streams s (origin k f) [] := by
  constructor
  · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  · intro i _
    rw [zero]
    simp [remainder, slowBits]
  · exact ⟨h.fast,h.slow,h.bit⟩

/-- Exact fixed execution of the arithmetic block, with empty stream
invariants at the layout required by the reference proof for this set. -/
theorem layout_cut (o : Oracle) {s : MachineState} {m : Message} {salts : CompleteSaltTape120}
    {r : Published} {p : Positions} {g : List Nat} (ok : Matches o m salts r)
    (pc : At 2976 s)
    (h : Scan p.card g (frontier p).length (leaves16 (frontier p)) s) :
    FixedCut o s 23 23 0 (fun v => At 2999 v ∧ v.mem = s.mem ∧
      LiveAt (8*p.card) p.card (frontier p).length (leaves16 (frontier p)) 0 v 4848615424 ∧
      Streams v (slowBase (fields o r.2 p)) [] ∧
      v.getReg .x25 = bv (encodeFields (fields o r.2 p)).length) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  have cap := actual_caps p
  let k := p.card
  let f := (frontier p).length
  let l := leaves16 (frontier p)
  have valid : linearOK s lengths := by
    simp only [lengths,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  let x := (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) +
    (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) <<< (1 : Nat)) + s.getReg .x16) <<< (3 : Nat)
  let a := (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) <<< (1 : Nat)) +
    s.getReg .x16 - (s.getReg .x16 <<< (3 : Nat))
  let y := ((((a <<< (1 : Nat)) + a) <<< (3 : Nat)) - a + w 7) >>> (3 : Nat) - s.getReg .x27
  have hx : x = w (392*k+24*f) := by unfold x; rw [h.size,h.count,mulA]
  have prod : (((a <<< (1 : Nat)) + a) <<< (3 : Nat)) - a = w k * w 575 + w f * w 46 := by
    calc
      _ = a * w 23 := by
        simp only [BitVec.shiftLeft_eq_mul_twoPow,
          show BitVec.twoPow 64 1 = w 2 from rfl, show BitVec.twoPow 64 3 = w 8 from rfl]
        simp only [w]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      _ = _ := by unfold a; rw [h.size,h.count,tailProduct _ _ lim cap.count]
  have hy : y = w ((tailBits k f l+7)/8) := by
    unfold y; rw [prod,h.lower,mulB _ _ _ lim cap]
  have len : x + y = w (wire k f l) := by rw [hx,hy]; exact BitVec.ofNat_add_ofNat _ _
  have start : s.getReg .x15 + x = w (origin k f) := by
    rw [h.out,hx]; exact BitVec.ofNat_add_ofNat 34359738368 _
  have pairs : s.getReg .x9 + w 536870912 = 4848615424 := by rw [h.trap]; rfl
  have live : LiveAt (8*k) k f l 0 (seq s lengths) 4848615424 :=
    ⟨h.loaded,rfl,h.trap,lengthIndex h.size,h.start,h.begin,h.endPtr,len,pairs,h.out,start,rfl⟩
  apply (fixedStraight pc lengths_code valid).imp
  rintro _ ⟨pt,rfl⟩
  rw [(fields_layout ok p).1,(fields_layout ok p).2.2]
  exact ⟨pt,rfl,live,initial_streams live rfl,len⟩

end C20B
