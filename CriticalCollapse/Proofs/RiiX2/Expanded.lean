module

public import CriticalCollapse.Proofs.RiiX2.R42B

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- Graph node RII-R42B (§2.2 L.80–83; source L.1396–1397): expansion
of the factorized solution gives both integrands and exponential signs of
the displayed general solution, without assuming GF. -/
theorem riiR42b_expandFactor {L q v u : ℝ} {I : ℝ → ℝ} :
    |u| ^ (-q) *
        Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q) +
          errorPrimitive I (curveU L q v) u)) * sourceG L q I v u =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU L q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) - errorPrimitive I (curveU L q v) u) -
      L / 4 * ∫ t in curveU L q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q) + errorPrimitive I (curveU L q v) t -
            errorPrimitive I (curveU L q v) u) := by
  let w : ℝ → ℝ := fun t => |t| ^ (2 - regionAlpha q) / (2 - regionAlpha q) +
    errorPrimitive I (curveU L q v) t
  let R := |u| ^ (-q) * Real.exp (-w u)
  have hkernel (t : ℝ) : R * solutionKernel q (regionAlpha q) I (curveU L q v) t =
      (|t| ^ (q + 1) / |u| ^ q) *
        Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) + errorPrimitive I (curveU L q v) t -
          errorPrimitive I (curveU L q v) u) := by
    rw [show (|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
        (2 - regionAlpha q) + errorPrimitive I (curveU L q v) t -
        errorPrimitive I (curveU L q v) u = w t + -w u by dsimp [w]; ring,
      Real.exp_add]
    dsimp [R, solutionKernel, w]
    rw [Real.rpow_neg (abs_nonneg u)]
    ring
  have hfirst : R * ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q *
      Real.exp (|curveU L q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU L q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) - errorPrimitive I (curveU L q v) u) := by
    rw [show (|curveU L q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
        (2 - regionAlpha q) - errorPrimitive I (curveU L q v) u =
        |curveU L q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q) + -w u by dsimp [w]; ring,
      Real.exp_add]
    dsimp [R]
    rw [Real.rpow_neg (abs_nonneg u)]
    ring
  change R * sourceG L q I v u = _
  unfold sourceG
  rw [mul_sub, hfirst]
  have hint : R * (∫ t in curveU L q v..u, solutionKernel q (regionAlpha q) I (curveU L q v) t) =
      ∫ t in curveU L q v..u, (|t| ^ (q + 1) / |u| ^ q) *
        Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) + errorPrimitive I (curveU L q v) t -
          errorPrimitive I (curveU L q v) u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => hkernel t)
  rw [show R * (L / 4 * (∫ t in curveU L q v..u,
      solutionKernel q (regionAlpha q) I (curveU L q v) t)) =
      L / 4 * (R * (∫ t in curveU L q v..u,
        solutionKernel q (regionAlpha q) I (curveU L q v) t)) by ring, hint]

/-- Graph node RII-R42B (§2.2 L.66–83; source L.1396–1397): the fully
expanded general solution formula, under exactly GF, C¹ f, continuous I,
and the source normalization at the actual C-curve. -/
theorem riiR42b_generalSolution {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a ≤ curveU |Λ| q v)
    (hI : ContinuousOn I (Icc a (curveU |Λ| q v)))
    (hf : ContDiffOn ℝ 1 f (Icc a (curveU |Λ| q v)))
    (hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt f
      (gfCoefficient q (regionAlpha q) I f u * f u) (Icc a (curveU |Λ| q v)) u)
    (h₁ : f (curveU |Λ| q v) = 1) {u : ℝ} (hu : u ∈ Icc a (curveU |Λ| q v)) :
    (f u * curveGamma |Λ| (regionAlpha q) u)⁻¹ =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU |Λ| q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q) - errorPrimitive I (curveU |Λ| q v) u) -
      |Λ| / 4 * ∫ t in curveU |Λ| q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q) + errorPrimitive I (curveU |Λ| q v) t -
            errorPrimitive I (curveU |Λ| q v) u) := by
  rw [(riiR42b hΛ hq hq1 hv ha hI hf hGF h₁).2.2.1 u hu]
  exact riiR42b_expandFactor

end CriticalCollapse.RiiX2
