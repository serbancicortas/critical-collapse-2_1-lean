-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import CriticalCollapse.Model.IsDevelopment
import CriticalCollapse.Internal.ClassicalContinuation

@[expose] public section

namespace CriticalCollapse

/-- **Classical continuation to `C³`.** Let `(Ω², r, φ)` be a development in the class of paper
Definition 2.3 with `k = 2` (`Ω² ∈ C²`, `r ∈ C³`, `φ ∈ C²`) of characteristic data `φd` on the
whole domain of dependence `{0 ≤ u ≤ v ≤ 2 r_in}` of the finite cone. (Such a development has
`∂_v r > 0` everywhere, i.e. no trapped or marginally trapped symmetry circles: `∂_v r > 0` on the
regular centre, `∂_u ∂_v r = Λ Ω² r / 2 ≤ 0`, and every point lies on an ingoing null segment
reaching the centre inside the domain.) If `φd` is `C³` on `[0, r_in]` and its third derivative
is Hölder continuous with an exponent `α > 1/2`, then the same fields form a classical `C³`
development (`Ω² ∈ C³`, `r ∈ C⁴`, `φ ∈ C³`) on that domain, including the centre, the top vertex
and the outgoing rays reflected from the centre. The hypothesis `α > 1/2` is sufficient (it gives
the ½-Dini condition on the third derivative) for focusing at the centre to lose no classical
derivative; in the flat test-field model, `H⁴` data alone do not suffice. -/
theorem classicalContinuation (Λ : ℝ) (hΛ : Λ < 0) (rIn : ℝ) (φd : ℝ → ℝ)
    (hφd : ContDiffOn ℝ 3 φd (Set.Icc 0 rIn))
    (α : ℝ) (hα : 1 / 2 < α) (K : ℝ)
    (hHol : ∀ x ∈ Set.Icc 0 rIn, ∀ y ∈ Set.Icc 0 rIn,
      |iteratedDerivWithin 3 φd (Set.Icc 0 rIn) x - iteratedDerivWithin 3 φd (Set.Icc 0 rIn) y| ≤
        K * |x - y| ^ α)
    (Ω2 r φ : ℝ × ℝ → ℝ) (hdev : IsDevelopment 2 Λ rIn φd (domainOfDependence rIn) Ω2 r φ) :
    IsDevelopment 3 Λ rIn φd (domainOfDependence rIn) Ω2 r φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.classicalContinuation Λ hΛ rIn φd hφd α hα K hHol Ω2 r φ hdev
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
