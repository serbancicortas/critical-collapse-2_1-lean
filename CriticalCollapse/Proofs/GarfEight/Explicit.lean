module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node P:garfinkle-approximation-proposition#explicit-solution
(arXiv v1 L.1055-1078; GARF-CLOSE L190-L269): the explicit triple solves all five
zero cosmological constant equations and has the complete centre normalized data.
The stronger all-real-parameter statement includes the paper's parameter range. -/
theorem garfinkleApproximationProposition_explicitSolution (c : ℝ) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 D0 (lapse c) radius (phi c)) ∧
    (∀ u : ℝ, u < 0 → radius (u,u) = 0 ∧
      partialV D0 radius (u,u) = 1/2 ∧ partialU D0 radius (u,u) = -(1/2) ∧
      phi c (u,u) = -c * Real.log (-u) ∧
      partialU D0 (phi c) (u,u) = partialV D0 (phi c) (u,u) ∧
      lapse c (u,u) = 1 ∧ partialU D0 (lapse c) (u,u) = 0 ∧
      partialV D0 (lapse c) (u,u) = 0) := by
  refine ⟨garfExact_solution c, ?_⟩
  intro u hu
  obtain ⟨hr, hru, hrv, hf, hfu, hfv, hQ, _, hQu, hQv⟩ := garfExact_centre c u hu
  exact ⟨hr, hrv, hru, hf, hfu.trans hfv.symm, hQ, hQu, hQv⟩

end CriticalCollapse.GarfEight
