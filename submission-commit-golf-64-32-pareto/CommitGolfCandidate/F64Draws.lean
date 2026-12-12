import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.C3PTranscript

namespace CommitGolfCandidate.F64
open CommitGolf OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64.C3P (flatten_get)
open TwoPermutationPrototype.PackedOpening (mapM_support)
set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] List.range List.mapM

/-! ### Explicit bijection between `GoodDraws` (`2048 × 4096`) and `CompleteSaltTape` -/

def unpairDraws (salts : CompleteSaltTape) : List (List PairWord) :=
  List.ofFn fun m : Fin 2048 =>
    List.ofFn fun p : Fin 4096 =>
      packPairs salts ⟨4096 * m.val + p.val, by change _ < 8388608; omega⟩

theorem good_unpairDraws (salts : CompleteSaltTape) : GoodDraws (unpairDraws salts) := by
  refine ⟨by simp only [unpairDraws, List.length_ofFn], fun xs hxs => ?_⟩
  simp only [unpairDraws, List.mem_ofFn] at hxs
  obtain ⟨m, rfl⟩ := hxs
  exact List.length_ofFn

private theorem restoreTiles {α : Type} (w : List (List α)) (rows cols : Nat) (z : α)
    (nr : w.length = rows) (nc : ∀ xs ∈ w, xs.length = cols) :
    (List.ofFn fun m : Fin rows => List.ofFn fun p : Fin cols =>
      w.flatten[cols * m.val + p.val]?.getD z) = w := by
  apply List.ext_getElem (by simpa only [List.length_ofFn] using nr.symm)
  intro m _ hm
  have len := nc _ (List.getElem_mem hm)
  simp only [List.getElem_ofFn]
  apply List.ext_getElem (by simpa only [List.length_ofFn] using len.symm)
  intro p _ hp
  have entry := flatten_get cols w m p nc (by omega)
  rw [List.getElem?_eq_getElem hm, Option.getD_some, List.getElem?_eq_getElem hp] at entry
  simp only [List.getElem_ofFn, entry, Option.getD_some]

theorem unpairDraws_pairedSaltTape (w : List (List PairWord)) (gw : GoodDraws w) :
    unpairDraws (pairedSaltTape w.flatten) = w := by
  let tbl : PairIndex → PairWord := fun idx => w.flatten[idx.val]?.getD 0
  have htap : pairedSaltTape w.flatten = unpackPairs tbl := rfl
  unfold unpairDraws
  rw [htap, pack_unpack_pairs]
  exact restoreTiles w 2048 4096 0 gw.1 gw.2

private theorem drawShape (rows cols : Nat) (w : List (List PairWord))
    (hw : w ∈ support ((List.range rows).mapM fun _ =>
      (List.range cols).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)))) :
    w.length = rows ∧ ∀ xs ∈ w, xs.length = cols := by
  obtain ⟨hl, hm⟩ := mapM_support _ _ w hw
  refine ⟨by simpa only [List.length_range] using hl, fun xs hxs => ?_⟩
  obtain ⟨_, _, hx⟩ := hm xs hxs
  simpa only [List.length_range] using (mapM_support _ _ xs hx).1

theorem pairDraws_good (w : List (List PairWord)) (hw : w ∈ support pairDraws) : GoodDraws w := by
  unfold pairDraws at hw
  exact drawShape 2048 4096 w hw

theorem pairedSaltTape_unpairDraws (salts : CompleteSaltTape) :
    pairedSaltTape (unpairDraws salts).flatten = salts := by
  let table : PairIndex → PairWord := fun i => (unpairDraws salts).flatten[i.val]?.getD 0
  change unpackPairs table = salts
  suffices eq : table = packPairs salts by rw [eq, unpack_pack_pairs]
  funext i
  have hi : i.val < 8388608 := i.isLt
  have block : i.val / 4096 < 2048 := by omega
  have slot : i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have read := flatten_get 4096 (unpairDraws salts) (i.val / 4096) (i.val % 4096)
    (good_unpairDraws salts).2 slot
  rw [Nat.div_add_mod] at read
  simp only [unpairDraws, List.getElem?_ofFn, dif_pos block, dif_pos slot, Option.getD_some] at read
  change (unpairDraws salts).flatten[i.val]?.getD 0 = packPairs salts i
  unfold unpairDraws
  rw [read, Option.getD_some]
  apply congrArg (packPairs salts)
  exact Fin.ext (Nat.div_add_mod i.val 4096)

end CommitGolfCandidate.F64
