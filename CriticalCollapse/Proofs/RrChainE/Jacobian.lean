module

public import CriticalCollapse.Proofs.Rrx294.JacobianCalculus

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
(arXiv v1 L.2766-2769): the second and third within-interval coordinate jets
obtained by differentiating the source inverse Jacobian. This is a calculus
helper; the chart and its uniform comparison still have to be supplied. -/
theorem jacobian_within_jets {a b eps ell0 : ℝ} {V ell : ℝ → ℝ}
    (hab : a < b) (hell : ContDiffOn ℝ 2 ell (Icc a b))
    (hV : ∀ w ∈ Icc a b, HasDerivWithinAt V
      (Real.exp (eps * (2-eps) * (ell w-ell0))) (Icc a b) w) :
    ∀ w ∈ Icc a b,
      derivWithin (derivWithin V (Icc a b)) (Icc a b) w =
        eps * (2-eps) * Real.exp (eps * (2-eps) * (ell w-ell0)) *
          derivWithin ell (Icc a b) w ∧
      derivWithin (derivWithin (derivWithin V (Icc a b)) (Icc a b)) (Icc a b) w =
        eps * (2-eps) * Real.exp (eps * (2-eps) * (ell w-ell0)) *
          (eps * (2-eps) * (derivWithin ell (Icc a b) w)^2 +
            derivWithin (derivWithin ell (Icc a b)) (Icc a b) w) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hfirst : EqOn (derivWithin V (Icc a b))
      (fun w => Real.exp (eps * (2-eps) * (ell w-ell0))) (Icc a b) := by
    intro w hw
    exact (hV w hw).derivWithin (hu w hw)
  have hsecond : EqOn (derivWithin (derivWithin V (Icc a b)) (Icc a b))
      (fun w => eps * (2-eps) * Real.exp (eps * (2-eps) * (ell w-ell0)) *
        derivWithin ell (Icc a b) w) (Icc a b) := by
    intro w hw
    rw [derivWithin_congr hfirst (hfirst hw)]
    exact (Rrx294.rrP_inverseJacobian_derivative
      ((hell.differentiableOn (by norm_num) w hw).hasDerivWithinAt)).derivWithin (hu w hw)
  intro w hw
  refine ⟨hsecond hw, ?_⟩
  rw [derivWithin_congr hsecond (hsecond hw)]
  have hdell : ContDiffOn ℝ 1 (derivWithin ell (Icc a b)) (Icc a b) :=
    hell.derivWithin hu (by norm_num)
  exact (Rrx294.rrP_inverseJacobian_second
    ((hell.differentiableOn (by norm_num) w hw).hasDerivWithinAt)
    ((hdell.differentiableOn (by norm_num) w hw).hasDerivWithinAt)).derivWithin (hu w hw)

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
(arXiv v1 L.2766-2769): both estimates with one coefficient fixed before the
point. Derivatives are within the closed interval, also at its endpoints.
This helper retains the explicit uniform Jacobian comparison coefficient K. -/
theorem jacobian_within_bounds {a b eps ell0 K : ℝ} {V ell : ℝ → ℝ}
    (hab : a < b) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hell : ContDiffOn ℝ 2 ell (Icc a b))
    (hV : ∀ w ∈ Icc a b, HasDerivWithinAt V
      (Real.exp (eps * (2-eps) * (ell w-ell0))) (Icc a b) w)
    (hsign : ∀ w ∈ Icc a b, 0 ≤ derivWithin ell (Icc a b) w)
    (hK : ∀ w ∈ Icc a b, Real.exp (eps * (2-eps) * (ell w-ell0)) ≤ K) :
    ∀ w ∈ Icc a b,
      |derivWithin (derivWithin V (Icc a b)) (Icc a b) w| ≤
        4 * K * eps * derivWithin ell (Icc a b) w ∧
      |derivWithin (derivWithin (derivWithin V (Icc a b)) (Icc a b)) (Icc a b) w| ≤
        4 * K * (eps * |derivWithin (derivWithin ell (Icc a b)) (Icc a b) w| +
          eps^2 * |derivWithin ell (Icc a b) w|^2) := by
  intro w hw
  obtain ⟨h2, h3⟩ := jacobian_within_jets hab hell hV w hw
  rw [h2, h3]
  obtain ⟨q2, q3⟩ := Rrx294.rrP_inverseJacobian_bounds he0 he1
    (Real.exp_pos _).le (hK w hw) (hsign w hw)
  have hK0 : 0 ≤ K := (Real.exp_pos _).le.trans (hK w hw)
  constructor
  · exact q2.trans (by nlinarith [mul_nonneg (mul_nonneg hK0 he0) (hsign w hw)])
  · rw [sq_abs]
    have hnon := mul_nonneg (mul_nonneg hK0 he0)
      (abs_nonneg (derivWithin (derivWithin ell (Icc a b)) (Icc a b) w))
    exact q3.trans (by nlinarith [hnon])

end CriticalCollapse.RrChainE
