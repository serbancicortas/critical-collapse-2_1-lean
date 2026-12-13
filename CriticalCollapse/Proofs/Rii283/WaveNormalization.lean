module

public import CriticalCollapse.Proofs.Rii283.WaveAlgebra

@[expose] public section

namespace CriticalCollapse.Rii283

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.824, L.1480–1486): the exact algebraic condition needed to normalize
the undivided scalar wave equation. At nonzero radius it is automatic; at zero
radius it is precisely vanishing of the scalar mixed derivative. -/
lemma wave_normalization_iff {r ru rv φu φv φuv : ℝ}
    (hw : 2 * r * φuv = -(ru * φv) - rv * φu) :
    (2 * φuv + r⁻¹ * ru * φv + r⁻¹ * rv * φu = 0) ↔ (r = 0 → φuv = 0) := by
  by_cases hr : r = 0
  · simp only [hr, inv_zero, zero_mul, add_zero, true_implies]
    constructor <;> intro h <;> linarith
  · have H : 2 * φuv + r⁻¹ * ru * φv + r⁻¹ * rv * φu = 0 := by
      field_simp [hr]
      nlinarith only [hw]
    exact iff_of_true H (fun h0 => False.elim (hr h0))

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.824, L.1480–1486): for the frozen source solution, the exact remaining
normalization obligation is stated directly in its within-domain derivatives.
This theorem adds no premise to the node's wave-equation input. -/
theorem differenceEquationPsi_normalization_obligation {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (2 * partialU D (partialV D φ) p + (r p)⁻¹ * partialU D r p * partialV D φ p +
      (r p)⁻¹ * partialV D r p * partialU D φ p = 0) ↔
      (r p = 0 → partialU D (partialV D φ) p = 0) :=
  wave_normalization_iff (hSol.2.2.2.2.2.2 p hp).1

end CriticalCollapse.Rii283
