module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.Cxt273.Continuation

/-!
# Provider for `CriticalCollapse.classicalContinuation`

This module restates the frozen statement verbatim and proves it using
`CriticalCollapse.Cxt273.classicalContinuation`.
Keep this module independent of the frozen anchor `CriticalCollapse.WCC2.ClassicalContinuation`.
-/

public section

namespace CriticalCollapse.Internal

theorem classicalContinuation (Λ : ℝ) (hΛ : Λ < 0) (rIn : ℝ) (φd : ℝ → ℝ)
    (hφd : ContDiffOn ℝ 3 φd (Set.Icc 0 rIn))
    (α : ℝ) (hα : 1 / 2 < α) (K : ℝ)
    (hHol : ∀ x ∈ Set.Icc 0 rIn, ∀ y ∈ Set.Icc 0 rIn,
      |iteratedDerivWithin 3 φd (Set.Icc 0 rIn) x - iteratedDerivWithin 3 φd (Set.Icc 0 rIn) y| ≤
        K * |x - y| ^ α)
    (Ω2 r φ : ℝ × ℝ → ℝ) (hdev : IsDevelopment 2 Λ rIn φd (domainOfDependence rIn) Ω2 r φ) :
    IsDevelopment 3 Λ rIn φd (domainOfDependence rIn) Ω2 r φ :=
  CriticalCollapse.Cxt273.classicalContinuation Λ hΛ rIn φd hφd α hα K hHol Ω2 r φ hdev

end CriticalCollapse.Internal

end
