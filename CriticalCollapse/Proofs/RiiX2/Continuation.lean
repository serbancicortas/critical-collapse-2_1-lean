module

public import CriticalCollapse.Proofs.BpMon4.GT08

@[expose] public section

namespace CriticalCollapse.RiiX2

/-- Graph node A:classicalContinuation#dvr-positive: every point of the full closed triangle has its future diagonal
point in that same triangle, so the GT-08(d) centre lower bound is positive. -/
theorem classicalContinuation_dvrPositive
    {Λ rIn : ℝ} {φd : ℝ → ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hdev : IsDevelopment 2 Λ rIn φd (domainOfDependence rIn) Ω2 r φ) :
    ∀ p ∈ domainOfDependence rIn, 0 < partialV (domainOfDependence rIn) r p := by
  intro p hp
  have hdiag : (p.2, p.2) ∈ domainOfDependence rIn :=
    ⟨hp.1.trans hp.2.1, le_rfl, hp.2.2⟩
  have h := BpMon4.gt08_diagonalLowerBound hdev hΛ hp hdiag
  exact h.2.trans_le h.1

end CriticalCollapse.RiiX2
