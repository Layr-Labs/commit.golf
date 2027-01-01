import CommitGolfCandidate.C20P.Step

/-! # C20-P. A list of DFS edge blocks. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def emitted (M : MachineState) : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | e :: es => (if emit M e.1 e.2.1 = 1 then [e.2.1] else []) ++ emitted M es

def gcount (M : MachineState) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | e :: es => (if e.2.2 = 1 then emit M e.1 e.2.1 else 0) + gcount M es

theorem one_len (M : MachineState) (p c : Nat) :
    (if emit M p c = 1 then [c] else []).length = emit M p c := by
  have := emit_le M p c
  split <;> simp <;> omega

theorem emitted_length_le (M : MachineState) (es : List (Nat × Nat × Nat)) :
    (emitted M es).length ≤ es.length := by
  induction es with
  | nil => simp [emitted]
  | cons e es ih =>
    simp only [emitted, List.length_append, one_len, List.length_cons]
    have := emit_le M e.1 e.2.1; omega

theorem run_edges {o : Oracle} {M : MachineState} (es : List (Nat × Nat × Nat))
    (ok : ∀ e ∈ es, e.1 < 1024 ∧ e.2.1 < 1024) (bits : ∀ n, n < 1024 → Bit (flagOf M n))
    (k2 : ∀ e ∈ es, (e.2.2 = 2 ↔ 256 ≤ e.2.1)) :
    ∀ (P f g : Nat) (L : List Nat) (s : MachineState), At P s → covers P (es.flatMap edgeCode) = true →
      DInv M f g L s → f + es.length ≤ 1000 →
      ∃ t, Reach o s t [] ∧ At (P + (es.flatMap edgeCode).length) t ∧
        DInv M (f + (emitted M es).length) (g + gcount M es) (L ++ emitted M es) t := by
  induction es with
  | nil =>
    intro P f g L s pc _ h _
    exact ⟨s, .refl s, by simpa using pc, by simpa [emitted, gcount] using h⟩
  | cons e es ih =>
    intro P f g L s pc code h sz
    obtain ⟨p, c, k⟩ := e
    have oe := ok (p, c, k) (by simp)
    rw [List.flatMap_cons, covers_append] at code
    rw [List.length_cons] at sz
    obtain ⟨u, ru, au, hu⟩ := edge_step (o := o) pc code.1 h oe.1 oe.2 (by omega)
      (bits p oe.1) (bits c oe.2) (k2 (p, c, k) (by simp))
    have le := emit_le M p c
    obtain ⟨t, rt, at', ht⟩ := ih (fun e he => ok e (by simp [he])) (fun e he => k2 e (by simp [he])) _ _ _ _ u au code.2 hu (by omega)
    refine ⟨t, ru.trans rt, ?_, ?_⟩
    · simpa only [List.flatMap_cons, List.length_append, Nat.add_assoc] using at'
    · have e1 : f + emit M p c + (emitted M es).length = f + (emitted M ((p, c, k) :: es)).length := by
        simp only [emitted, List.length_append, one_len]; omega
      have e2 : g + (if k = 1 then emit M p c else 0) + gcount M es = g + gcount M ((p, c, k) :: es) := by
        simp only [gcount]; omega
      have e3 : L ++ (if emit M p c = 1 then [c] else []) ++ emitted M es = L ++ emitted M ((p, c, k) :: es) := by
        simp only [emitted, List.append_assoc]
      rw [e1, e2, e3] at ht
      exact ht

theorem gcount_eq (M : MachineState) (es : List (Nat × Nat × Nat))
    (h : ∀ e ∈ es, (e.2.2 = 1 ↔ e.2.1 < 128)) :
    gcount M es = ((emitted M es).filter (fun n => decide (n < 128))).length := by
  induction es with
  | nil => simp [gcount, emitted]
  | cons e es ih =>
    obtain ⟨p, c, k⟩ := e
    have hk := h (p, c, k) (by simp)
    simp only [gcount, emitted, List.filter_append, List.length_append]
    rw [ih (fun e he => h e (by simp [he]))]
    have le := emit_le M p c
    by_cases e1 : emit M p c = 1
    · by_cases k1 : k = 1
      · have : c < 128 := hk.mp k1
        simp [e1, k1, this]
      · have : ¬ c < 128 := fun x => k1 (hk.mpr x)
        simp [e1, k1, this]
    · have e0 : emit M p c = 0 := by omega
      simp [e0]

theorem emitted_mem (M : MachineState) (es : List (Nat × Nat × Nat)) (n : Nat)
    (h : n ∈ emitted M es) : ∃ e ∈ es, e.2.1 = n ∧ emit M e.1 e.2.1 = 1 := by
  induction es with
  | nil => simp [emitted] at h
  | cons e es ih =>
    simp only [emitted, List.mem_append] at h
    rcases h with h | h
    · by_cases e1 : emit M e.1 e.2.1 = 1
      · rw [if_pos e1] at h
        have : n = e.2.1 := by simpa using h
        exact ⟨e, by simp, this.symm, e1⟩
      · rw [if_neg e1] at h; simp at h
    · obtain ⟨e', he', a, b⟩ := ih h
      exact ⟨e', by simp [he'], a, b⟩

/-- The listed range filter equals the list filter. -/
theorem filter_range_len (L : List Nat) (F : Nat → Nat)
    (h : ∀ t, t < L.length → L[t]? = some (F t)) (q : Nat → Bool) :
    ((List.range L.length).filter (fun t => q (F t))).length = (L.filter q).length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    have h' : ∀ t, t < L.length → L[t]? = some (F t) := by
      intro t ht
      have := h t (by simp; omega)
      rwa [List.getElem?_append_left ht] at this
    have ha : F L.length = a := by
      have := h L.length (by simp)
      simp at this
      exact this.symm
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, ih h']
    rw [List.filter_singleton, List.filter_singleton, ha]
    cases q a <;> rfl

end C20P
