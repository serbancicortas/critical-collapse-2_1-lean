module

public import CriticalCollapse.Proofs.RiiX2.Expanded

@[expose] public section

namespace CriticalCollapse.Ready141

open Set MeasureTheory RiiX2

/-- Graph node P:computation-remark#linear-ode-integrating-factor-general
(arXiv v1 L.1454-1456; RII-MAIN-GAPS §2.2). Under the general-Ode
hypotheses and normalization `f|_C = 1`, this is the source formula for
`1/(f gamma_{C,a})` on the full closed characteristic interval. -/
theorem linearOdeIntegratingFactorGeneral {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a ≤ curveU |Λ| q v)
    (hI : ContinuousOn I (Icc a (curveU |Λ| q v)))
    (hf : ContDiffOn ℝ 1 f (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u)
      (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) {u : ℝ}
    (hu : u ∈ Icc a (curveU |Λ| q v)) :
    (f u * curveGamma |Λ| (regionAlpha q) u)⁻¹ =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU |Λ| q v| ^ (2 - regionAlpha q) -
          |u| ^ (2 - regionAlpha q)) / (2 - regionAlpha q) -
          errorPrimitive I (curveU |Λ| q v) u) -
      |Λ| / 4 * ∫ t in curveU |Λ| q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q) + errorPrimitive I (curveU |Λ| q v) t -
            errorPrimitive I (curveU |Λ| q v) u) := by
  exact riiR42b_generalSolution hΛ hq hq1 hv ha hI hf hGF h₁ hu

end CriticalCollapse.Ready141
