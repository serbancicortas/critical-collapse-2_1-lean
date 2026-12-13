module

public import CriticalCollapse.Proofs.RiiX2.R42B

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set

/-- Graph node RII-R42B (§2.3 L.93): on each nondegenerate source interval,
the proved within-domain derivative gives the literal derivWithin identity,
including both endpoints. The bundled theorem riiR42b itself allows a=s. -/
theorem riiR42b_logDerivative {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a < curveU |Λ| q v)
    (hI : ContinuousOn I (Icc a (curveU |Λ| q v)))
    (hf : ContDiffOn ℝ 1 f (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u) (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) {u : ℝ} (hu : u ∈ Icc a (curveU |Λ| q v)) :
    derivWithin (fun t => Real.log (sourceG |Λ| q I v t)) (Icc a (curveU |Λ| q v)) u =
      Λ / 4 * f u * curveGamma |Λ| (regionAlpha q) u * |u| := by
  exact ((riiR42b hΛ hq hq1 hv ha.le hI hf hGF h₁).2.2.2 u hu).derivWithin
    (uniqueDiffOn_Icc ha u hu)

end CriticalCollapse.RiiX2
