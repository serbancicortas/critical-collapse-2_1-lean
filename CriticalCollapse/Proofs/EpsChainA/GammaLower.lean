module

public import CriticalCollapse.Proofs.Eps290.ConeGamma

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L788–795, L2353–2354), analytic monotonicity input. A positive
quotient lapse whose logarithmic Raychaudhuri derivative is nonnegative
cannot decrease along the cone, including its one-sided initial endpoint. -/
theorem coneGamma_lower_bound {S : Set ℝ} (hS : Convex ℝ S)
    {g q : ℝ → ℝ} {a : ℝ} (ha : a ∈ S)
    (hg : ∀ x ∈ S, 0 < g x)
    (hd : ∀ x ∈ S, HasDerivWithinAt (fun t => Real.log (g t)) (q x) S x)
    (hq : ∀ x ∈ S, 0 ≤ q x) :
    ∀ x ∈ S, a ≤ x → g a ≤ g x := by
  have hm : MonotoneOn (fun t => Real.log (g t)) S :=
    monotoneOn_of_hasDerivWithinAt_nonneg hS
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      (fun x hx => hq x (interior_subset hx))
  intro x hx hax
  have H := Real.exp_le_exp.mpr (hm ha hx hax)
  simpa only [Real.exp_log (hg a ha),Real.exp_log (hg x hx)] using H

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L2311–2317, L2342–2343, L2353–2354), source-data intermediate.
The normalized background ODE and nonnegative radius prove gamma>=2
throughout the interior cone. This supplies the lower bound used when
estimating gamma^((1-epsilon)^2), without assuming a bootstrap estimate. -/
theorem interiorConeGamma_ge_two
    {a : ℝ} (ha : a < 0) {r phi O : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0))
    (hO : ∀ x ∈ Ico a 0, 0 < O x)
    (hrv : ∀ x ∈ Ico a 0, 0 < derivWithin r (Ico a 0) x)
    (hr0 : ∀ x ∈ Ico a 0, 0 ≤ r x)
    (hODE : ∀ x ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.interiorLapseCoefficient a 0 r phi x) (Ico a 0) x)
    (hbase : O a = 1) (hrbase : derivWithin r (Ico a 0) a = 1/2) :
    ∀ x ∈ Ico a 0, 2 ≤ O x / derivWithin r (Ico a 0) x := by
  have hder := Eps290.coneLogGamma_derivative hr hO hrv hODE
  have H := coneGamma_lower_bound (convex_Ico a 0) ⟨le_rfl,ha⟩
    (fun x hx => div_pos (hO x hx) (hrv x hx)) hder
    (fun x hx => div_nonneg (mul_nonneg (hr0 x hx) (sq_nonneg _)) (hrv x hx).le)
  intro x hx
  have hx' := H x hx hx.1
  simpa only [hbase,hrbase,one_div_div,div_one] using hx'

end CriticalCollapse.EpsChainA
