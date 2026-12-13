module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Proofs.Rii295.ScalarApprox

/-!
# Exact statement wrapper for the phiA characterization seal

: the statement is copied verbatim from the frozen
`CriticalCollapse.phiACharacterization` anchor, with only the theorem name changed.
The proof uses the landed, audited Rii295 characterization.
This module must not import the frozen characterization anchor.
-/

public section

namespace CriticalCollapse.PhiaSeal

theorem phiACharacterization_exact (c : ℝ) (hc : 0 < c) (Λ : ℝ) (hΛ : Λ < 0) (θC φC : ℝ → ℝ)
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
  by exact CriticalCollapse.Rii295.phiACharacterization c hc Λ hΛ θC φC u hu hθ

end CriticalCollapse.PhiaSeal

end
