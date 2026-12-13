module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Proofs.PhiaSeal.Exact

/-!
# Provider for `CriticalCollapse.phiACharacterization`

This module restates the frozen statement verbatim and proves it using
`CriticalCollapse.PhiaSeal.phiACharacterization_exact`, which follows from the Rii295 theorem.
Keep this module independent of the frozen anchor `CriticalCollapse.Section4.PhiACharacterization`.
-/

public section

namespace CriticalCollapse.Internal

theorem phiACharacterization (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0) (θC φC : ℝ → ℝ)
    (u : ℝ) (hu : u < 0) (hθ : ContinuousOn θC (Set.Ico (vCurve c Λ u) 0)) :
    phiA c Λ θC φC (u, vCurve c Λ u) = φC u ∧
      (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
        HasDerivWithinAt (fun v' => phiA c Λ θC φC (u, v'))
          (thetaA c Λ θC (u, v) * dvRA c Λ (u, v) / Real.sqrt (-u / 2))
          (Set.Ici (vCurve c Λ u)) v) ∧
      ∀ g : ℝ → ℝ, g (vCurve c Λ u) = φC u →
        (∀ v ∈ Set.Ico (vCurve c Λ u) 0,
          HasDerivWithinAt g (thetaA c Λ θC (u, v) * dvRA c Λ (u, v) / Real.sqrt (-u / 2))
            (Set.Ici (vCurve c Λ u)) v) →
        ∀ v ∈ Set.Ico (vCurve c Λ u) 0, g v = phiA c Λ θC φC (u, v) :=
  by exact CriticalCollapse.PhiaSeal.phiACharacterization_exact c hc Λ hΛ θC φC u hu hθ

end CriticalCollapse.Internal

end
