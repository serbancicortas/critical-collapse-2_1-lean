module

public import CriticalCollapse.Proofs.LocexJet2.DomainAssembly

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean

/-- Graph node LOCEX-JET: identical centre jets
on the centre interval have identical first temporal derivatives there. -/
theorem locexJet_trace_congr {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    (f : ℝ × ℝ → ℝ) (i : ℕ) :
    EqOn (derivWithin (centreJet D f i) I) (derivWithin (centreJet E f i) I) I := by
  intro t ht
  exact derivWithin_congr (he f i) (he f i ht)

/-- Graph node LOCEX-JET: identical centre jets
have identical second temporal derivatives, without extending the datum globally. -/
theorem locexJet_trace_second_congr {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    (f : ℝ × ℝ → ℝ) (i : ℕ) :
    EqOn (derivWithin (derivWithin (centreJet D f i) I) I)
      (derivWithin (derivWithin (centreJet E f i) I) I) I := by
  intro t ht
  exact derivWithin_congr (locexJet_trace_congr he f i) (locexJet_trace_congr he f i ht)

/-- Graph node LOCEX-JET, J-r: the
radius recursion transfers between domains with the same centre jets. -/
theorem locexJet_radius_recursion_transfer {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    {Λ : ℝ} {r W : ℝ × ℝ → ℝ} {l : ℕ} (h : RadiusJetRecursion D I Λ r W l) :
    RadiusJetRecursion E I Λ r W l := by
  intro t ht
  have hJ := fun f i => he f i ht
  have hTT := fun f i => locexJet_trace_second_congr he f i ht
  simpa only [hJ,hTT] using h t ht

/-- Graph node LOCEX-JET, J-W: the full
lapse recursion transfers, including the temporal trace derivatives and product sums. -/
theorem locexJet_lapse_recursion_transfer {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    {Λ : ℝ} {W φ : ℝ × ℝ → ℝ} {l : ℕ} (h : LapseJetTraceRecursion D I Λ W φ l) :
    LapseJetTraceRecursion E I Λ W φ l := by
  intro t ht
  have hJ := fun f i => he f i ht
  have hT := fun f i => locexJet_trace_congr he f i ht
  have hTT := fun f i => locexJet_trace_second_congr he f i ht
  simpa only [hJ,hT,hTT] using h t ht

/-- Graph node LOCEX-JET, J-φ: the
paper scalar recursion transfers between domains with the same centre jets. -/
theorem locexJet_scalar_recursion_transfer {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    {r φ : ℝ × ℝ → ℝ} {l : ℕ} (h : ScalarJetRecursion D I r φ l) :
    ScalarJetRecursion E I r φ l := by
  intro t ht
  have hJ := fun f i => he f i ht
  have hT := fun f i => locexJet_trace_congr he f i ht
  have hTT := fun f i => locexJet_trace_second_congr he f i ht
  simpa only [hJ,hT,hTT] using h t ht

end CriticalCollapse.LocexJet2
