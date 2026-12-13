module

public import CriticalCollapse.Proofs.RiiX2.R42B

@[expose] public section

namespace CriticalCollapse.RiiX2R

open Set CriticalCollapse.RiiX2

/-- Graph node RII-R42B as amended by (§2.2-2.3 L.66-99):
for `a ≤ u_C(v)` the general solution formula, `f > 0`, `G > 0` and the
factorization hold on `[a, u_C(v)]`; the logarithmic derivative identity holds
only on the nondegenerate interval `a < u_C(v)`, and at the degenerate corner
`a = u_C(v)` only the integrated form
`exp ∫_{u_C}^{a} (|Λ|/4)|t| f γ = G(a)/G(u_C) = 1` is asserted. -/
theorem riiR42b {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a ≤ curveU |Λ| q v)
    (hI : ContinuousOn I (Icc a (curveU |Λ| q v)))
    (hf : ContDiffOn ℝ 1 f (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u) (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) :
    (∀ u ∈ Icc a (curveU |Λ| q v), 0 < f u) ∧
    (∀ u ∈ Icc a (curveU |Λ| q v), 0 < sourceG |Λ| q I v u) ∧
    (∀ u ∈ Icc a (curveU |Λ| q v),
      (f u * curveGamma |Λ| (regionAlpha q) u)⁻¹ = |u| ^ (-q) *
        Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q) +
          errorPrimitive I (curveU |Λ| q v) u)) * sourceG |Λ| q I v u) ∧
    ((a < curveU |Λ| q v →
      ∀ u ∈ Icc a (curveU |Λ| q v),
        HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
          (Λ / 4 * f u * curveGamma |Λ| (regionAlpha q) u * |u|)
          (Icc a (curveU |Λ| q v)) u) ∧
     (a = curveU |Λ| q v →
      Real.exp (∫ t in curveU |Λ| q v..a,
        (|Λ| / 4) * |t| * f t * curveGamma |Λ| (regionAlpha q) t) =
        sourceG |Λ| q I v a / sourceG |Λ| q I v (curveU |Λ| q v) ∧
      sourceG |Λ| q I v a / sourceG |Λ| q I v (curveU |Λ| q v) = 1)) := by
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  obtain ⟨h1, h2, h3, h4⟩ := CriticalCollapse.RiiX2.riiR42b hΛ hq hq1 hv ha hI hf hGF h₁
  refine ⟨h1, h2, h3, fun hlt => h4, fun heq => ?_⟩
  have hpos : 0 < sourceG |Λ| q I v (curveU |Λ| q v) :=
    riiR42b_sourceG_pos hL hq hv le_rfl
  rw [heq]
  simp [hpos.ne']

end CriticalCollapse.RiiX2R
