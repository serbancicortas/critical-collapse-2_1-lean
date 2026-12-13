module

public import CriticalCollapse.Proofs.RiiX2.LogDerivative

@[expose] public section

namespace CriticalCollapse.SmallA150

open Set RiiX2

/-- Graph node P:computation-remark#log-derivative-formula-general
(arXiv v1 L.1458-1460, eq. "general formula needer for dv r";
RII-MAIN-GAPS §2.3). Under the general-ODE hypotheses (`f|_C = 1`, `(GF)` with a
continuous error term `I`), the displayed `G` (`sourceG`, with `J = errorPrimitive`)
is positive on `[a, u_C(v)]` (equivalently `f > 0`, both hold), and
`(Λ/4) f γ_{C,a} |u| = ∂_u log G(u)` as a within-domain derivative on the closed
interval. -/
theorem logDerivativeFormulaGeneral {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a ≤ curveU |Λ| q v)
    (hI : ContinuousOn I (Icc a (curveU |Λ| q v)))
    (hf : ContDiffOn ℝ 1 f (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u)
      (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) :
    (∀ u ∈ Icc a (curveU |Λ| q v), 0 < f u ∧ 0 < sourceG |Λ| q I v u) ∧
    (∀ u ∈ Icc a (curveU |Λ| q v),
      HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
        (Λ / 4 * f u * curveGamma |Λ| (regionAlpha q) u * |u|)
        (Icc a (curveU |Λ| q v)) u) := by
  have h := riiR42b hΛ hq hq1 hv ha hI hf hGF h₁
  exact ⟨fun u hu => ⟨h.1 u hu, h.2.1 u hu⟩, h.2.2.2⟩

end CriticalCollapse.SmallA150
