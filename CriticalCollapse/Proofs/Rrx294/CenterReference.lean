module

public import CriticalCollapse.Proofs.Ria279.UniformRootSeven
public import CriticalCollapse.Proofs.Ria279.ClippedParametersEight

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set NCData Ri211 Riabc272
open scoped ContDiff

/-- Graph node RR-63-A, reference-solution intermediate
:
one cutoff, fixed before epsilon and the cone, supplies the unique smooth
centre-data reference solution at every epsilon parameter. The actual
epsilon-development identification is a separate remaining step. -/
theorem rr63a_centerReference {n : ℕ} {Λ c : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) :
    ∃ U > 0, U ≤ 1 ∧ ∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / 16 →
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ
          (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) Ω r φ) ∧
        HasCenterData (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn)
          (phiCenterLog (cEps c eps)) Ω r φ ∧
        ContDiffOn ℝ ∞ Ω (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) ∧
        ContDiffOn ℝ ∞ r (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) ∧
        ContDiffOn ℝ ∞ φ (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) ∧
        ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ
            (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) Ω' r' φ' →
          HasCenterData (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn)
            (phiCenterLog (cEps c eps)) Ω' r' φ' →
          EqOn Ω Ω' (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) ∧
          EqOn r r' (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) ∧
          EqOn φ φ' (regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn) := by
  obtain ⟨U, hU, hU1, hfamily⟩ := Ria279.rr63aU_existence7 hn hΛ
  refine ⟨U, hU, hU1, ?_⟩
  intro eps he0 he1 uIn hu hcut
  exact hfamily (cEps c eps) (curveCoeffEps c Λ eps) uIn
    (Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he0 he1) hu hcut

end CriticalCollapse.Rrx294
