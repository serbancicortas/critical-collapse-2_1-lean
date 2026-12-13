module

public import CriticalCollapse.Proofs.Reg41b.Milestones

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set B0

/-- Reuse helper for #mixed-derivative-continuity (arXiv v1 L.1850, L.1815):
the landed Q0/Q1' theorem supplies all three explicitly named mixed extensions.
The carrier is the original B0 Region II carrier, with derivatives within that
carrier. No identification with derivatives of an extension is assumed. -/
theorem mixedDerivativeContinuity_of_reg41Inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' B0.regionII n Λ uIn
    let C := coneC0minus uIn
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialV R (partialV R (fun p => Real.log (Ω2 p))))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialU R (partialV R (partialV R r)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialV R (partialV R (partialV R r)))) R) := by
  obtain ⟨_, hl, hr⟩ := b0Reg41_wordExtensions hn hΛ h
  refine ⟨?_, ?_, ?_⟩
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hl 3 le_rfl ![true, false, false]
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hr 4 le_rfl ![true, true, false, false]
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hr 4 le_rfl ![true, false, false, false]

/-- Reuse helper for #pure-du-derivative-continuity (arXiv v1 L.1835, L.1819):
all ordered words with at least two u derivatives have continuous extensions,
including the near-pure words named in the graph title. This states the
extensions directly rather than introducing a new result carrier. -/
theorem pureDuDerivativeContinuity_of_reg41Inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' B0.regionII n Λ uIn
    let C := coneC0minus uIn
    (∀ f ∈ ({φ, fun p => Real.log (Ω2 p)} : Set (ℝ × ℝ → ℝ)),
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧ EqOn F (partialU R (partialU R f)) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
        EqOn F (partialU R (partialU R (partialV R f))) R) ∧
      (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
        EqOn F (partialU R (partialU R (partialU R f))) R)) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialU R (partialU R r))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialU R (partialU R (partialV R r)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialU R (partialU R (partialU R r)))) R) := by
  obtain ⟨hφ, hl, hr⟩ := b0Reg41_wordExtensions hn hΛ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    have hfW : Reg41WordExtensions (toUV n '' B0.regionII n Λ uIn)
        (coneC0minus uIn) 3 f := by
      simp only [mem_insert_iff, mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact hφ
      · exact hl
    refine ⟨?_, ?_, ?_⟩
    · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
        hfW 2 (by omega) ![true, true]
    · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
        hfW 3 le_rfl ![true, true, false]
    · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
        hfW 3 le_rfl ![true, true, true]
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hr 3 (by omega) ![true, true, true]
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hr 4 le_rfl ![true, true, true, false]
  · simpa [reg41Word, reg41Partial_true, reg41Partial_false, Fin.tail] using
      hr 4 le_rfl ![true, true, true, true]

end CriticalCollapse.RiiOwnerC
