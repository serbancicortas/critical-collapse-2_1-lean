module

public import CriticalCollapse.Proofs.RiiX2.Solution
public import CriticalCollapse.Proofs.RiiX2.Curve

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- The exact G of RII-MAIN-GAPS §2.3 L.87, with s=u_C(v), α=q(q+1),
and q=c². The definition includes both source coefficients and signs. -/
noncomputable def sourceG (L q : ℝ) (I : ℝ → ℝ) (v u : ℝ) : ℝ :=
  (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q *
    Real.exp (|curveU L q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q)) -
  L / 4 * ∫ t in curveU L q v..u, solutionKernel q (regionAlpha q) I (curveU L q v) t

/-- Graph node RII-R42B (§2.2 L.81): the C-curve identity rewrites the
normalized primitive as precisely the paper's G. -/
theorem sourceG_eq_normalized {L q v : ℝ} {I : ℝ → ℝ}
    (hL : 0 < L) (hq : 0 < q) (hv : v < 0) (u : ℝ) :
    sourceG L q I v u = normalizedG L q (regionAlpha q) I (curveU L q v) u := by
  have hH : L / 4 * explicitFactor q (regionAlpha q) I (curveU L q v) (curveU L q v) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q *
        Real.exp (|curveU L q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q)) := by
    unfold explicitFactor errorPrimitive
    simp only [intervalIntegral.integral_same, add_zero]
    rw [← mul_assoc, curveU_coefficient hL hq hv]
  unfold sourceG normalizedG
  rw [mul_sub, hH]

/-- Graph node RII-R42B (§2.3 L.89): G is positive unconditionally, using
only its oriented positive kernel, independently of GF or f. -/
theorem riiR42b_sourceG_pos {L q v u : ℝ} {I : ℝ → ℝ}
    (hL : 0 < L) (hq : 0 < q) (hv : v < 0) (hu : u ≤ curveU L q v) :
    0 < sourceG L q I v u := by
  rw [sourceG_eq_normalized hL hq hv]
  exact normalizedG_pos hL (curveU_neg hL hv) (show u ∈ Icc u (curveU L q v) from ⟨le_rfl, hu⟩)

/-- Graph node RII-R42B (§2.2–2.3 L.66–99): the source general solution
and HasDerivWithinAt log identity on the closed admissible u interval.
The coefficient and positivity are derived internally. At a singleton this
is weaker than a literal derivWithin equality; see BoundaryAudit.lean. -/
theorem riiR42b {Λ q v a : ℝ} {I f : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (_ha : a ≤ curveU |Λ| q v)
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
    (∀ u ∈ Icc a (curveU |Λ| q v),
      HasDerivWithinAt (fun t => Real.log (sourceG |Λ| q I v t))
        (Λ / 4 * f u * curveGamma |Λ| (regionAlpha q) u * |u|)
        (Icc a (curveU |Λ| q v)) u) := by
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  have hs := curveU_neg (q := q) hL hv
  have hα : regionAlpha q ≠ 2 := ne_of_lt (regionAlpha_lt_two hq hq1)
  have hGeq : sourceG |Λ| q I v = normalizedG |Λ| q (regionAlpha q) I (curveU |Λ| q v) :=
    funext (sourceG_eq_normalized hL hq hv)
  refine ⟨riiR42b_positive hs hI hf hGF h₁, ?_, ?_, ?_⟩
  · intro u hu
    exact riiR42b_sourceG_pos hL hq hv hu.2
  · intro u hu
    rw [hGeq]
    exact riiR42b_factorizedNormalized hL hs hα hI hf hGF h₁ hu
  · intro u hu
    rw [hGeq]
    have hd := riiR42b_logNormalized hL hs hα hI hf hGF h₁ hu
    convert hd using 1
    have habs : |u| ≠ 0 := abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
    unfold curveGamma
    rw [show 1 - regionAlpha q = -regionAlpha q + 1 by ring,
      Real.rpow_add_one habs, abs_of_neg hΛ]
    field_simp [ne_of_lt hΛ]

end CriticalCollapse.RiiX2
