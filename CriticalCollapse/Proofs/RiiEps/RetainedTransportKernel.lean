module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- RIIE1-D2SHARP (RR-O2 §8.2), the characteristic integral and
its kernel bound for the second radial scalar transport. The two
factors in the integrating factor are the radius and the outgoing
radius derivative along the characteristic. The sign assumptions
give a propagator between zero and one in the backward integration. -/
theorem retained_second_scalar_transport {L u uC : ℝ}
    {radius radiusV radiusU gamma theta source : ℝ → ℝ}
    (hu : u ≤ uC) (hL : L ≤ 0)
    (hr : ∀ s ∈ Icc u uC, 0 < radius s)
    (hrV : ∀ s ∈ Icc u uC, 0 < radiusV s)
    (hrU : ∀ s ∈ Icc u uC, radiusU s ≤ 0)
    (hg : ∀ s ∈ Icc u uC, 0 ≤ gamma s)
    (hR : ∀ s ∈ Icc u uC, HasDerivWithinAt radius (radiusU s) (Icc u uC) s)
    (hRV : ∀ s ∈ Icc u uC,
      HasDerivWithinAt radiusV (L/2 * gamma s * radius s * radiusV s) (Icc u uC) s)
    (hsource : ContinuousOn source (Icc u uC))
    (htheta : ∀ s ∈ Icc u uC, HasDerivWithinAt theta
      (-(radiusU s/(2*radius s) + L*gamma s*radius s)*theta s + source s)
      (Icc u uC) s) :
    let K := fun s => Real.sqrt (radius s/radius u)*(radiusV s/radiusV u)^2
    (∀ s ∈ Icc u uC, 0 ≤ K s ∧ K s ≤ 1) ∧
    theta u = K uC*theta uC - ∫ s in u..uC, K s*source s := by
  intro K
  have huI : u ∈ Icc u uC := ⟨le_rfl,hu⟩
  have hantiR : AntitoneOn radius (Icc u uC) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hR s hs).continuousWithinAt)
      (fun s hs => (hR s (interior_subset hs)).mono interior_subset)
      (fun s hs => hrU s (interior_subset hs))
  have hantiV : AntitoneOn radiusV (Icc u uC) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hRV s hs).continuousWithinAt)
      (fun s hs => (hRV s (interior_subset hs)).mono interior_subset)
    intro s hs
    have h := interior_subset hs
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hL (by norm_num))
          (hg s h)) (hr s h).le) (hrV s h).le
  refine ⟨?_,?_⟩
  · intro s hs
    have hratioR : radius s/radius u ≤ 1 :=
      (div_le_one (hr u huI)).mpr (hantiR huI hs hs.1)
    have hratioV : radiusV s/radiusV u ≤ 1 :=
      (div_le_one (hrV u huI)).mpr (hantiV huI hs hs.1)
    have hratioV0 : 0 ≤ radiusV s/radiusV u := div_nonneg (hrV s hs).le (hrV u huI).le
    have hroot : Real.sqrt (radius s/radius u) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratioR
    have hsquare : (radiusV s/radiusV u)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hratioV0 hratioV 2
    refine ⟨by dsimp only [K]; positivity,?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) hroot).trans hsquare
  let m := fun s => Real.sqrt (radius s)*radiusV s^2
  have hM : 0 < m u := mul_pos (Real.sqrt_pos.2 (hr u huI)) (sq_pos_of_pos (hrV u huI))
  have hm (s : ℝ) (hs : s ∈ Icc u uC) : HasDerivWithinAt m
      ((radiusU s/(2*radius s) + L*gamma s*radius s)*m s) (Icc u uC) s := by
    have hh := ((hR s hs).sqrt (hr s hs).ne').mul ((hRV s hs).pow 2)
    convert hh using 1
    dsimp only [m, Pi.pow_apply]
    have ht := Real.sqrt_pos.2 (hr s hs)
    field_simp [(hr s hs).ne',ht.ne']
    rw [pow_two (Real.sqrt (radius s)),Real.mul_self_sqrt (hr s hs).le]
    ring
  have hprod (s : ℝ) (hs : s ∈ Icc u uC) :
      HasDerivWithinAt (fun t => m t*theta t) (m s*source s) (Icc u uC) s := by
    convert (hm s hs).mul (htheta s hs) using 1
    ring
  have hINT : IntervalIntegrable (fun s => m s*source s) volume u uC := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact (show ContinuousOn m (Icc u uC) from fun s hs =>
      (hm s hs).continuousWithinAt).mul hsource
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
    (fun s hs => (hprod s hs).continuousWithinAt)
    (fun s hs => ((hprod s ⟨hs.1.le,hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt) hINT
  have hK (s : ℝ) : K s = m s/m u := by
    dsimp only [K,m]
    rw [Real.sqrt_div' (radius s) (hr u huI).le,div_pow, mul_div_mul_comm]
  simp only [hK]
  have hI :
      (∫ s in u..uC, m s/m u*source s) = (∫ s in u..uC, m s*source s)/m u := by
    simp_rw [div_mul_eq_mul_div]
    exact intervalIntegral.integral_div (m u) (fun s => m s*source s)
  rw [hI,hFTC]
  field_simp [hM.ne']
  ring

/-- RIIE1-D2SHARP (RR-O2 §8.2 and review C-AQ): the exact
paired characteristic formula. The difference of transport coefficients
multiplies the background second derivative, with `1-eps` retained.
This gives the integral whose source terms enter the retained-weight estimates. -/
theorem retained_paired_second_scalar_transport {L u uC eps : ℝ}
    {radius radiusV radiusU gamma thetaE thetaB sourceE sourceB coeffB : ℝ → ℝ}
    (hu : u ≤ uC) (hL : L ≤ 0)
    (hr : ∀ s ∈ Icc u uC, 0 < radius s)
    (hrV : ∀ s ∈ Icc u uC, 0 < radiusV s)
    (hrU : ∀ s ∈ Icc u uC, radiusU s ≤ 0)
    (hg : ∀ s ∈ Icc u uC, 0 ≤ gamma s)
    (hR : ∀ s ∈ Icc u uC, HasDerivWithinAt radius (radiusU s) (Icc u uC) s)
    (hRV : ∀ s ∈ Icc u uC,
      HasDerivWithinAt radiusV (L/2 * gamma s * radius s * radiusV s) (Icc u uC) s) :
    let coeffE := fun s => radiusU s/(2*radius s) + L*gamma s*radius s
    let diff := fun s => thetaE s-(1-eps)*thetaB s
    let source := fun s =>
      sourceE s-(1-eps)*sourceB s-(1-eps)*(coeffE s-coeffB s)*thetaB s
    let K := fun s => Real.sqrt (radius s/radius u)*(radiusV s/radiusV u)^2
    ContinuousOn source (Icc u uC) →
    (∀ s ∈ Icc u uC, HasDerivWithinAt thetaE
      (-coeffE s*thetaE s + sourceE s) (Icc u uC) s) →
    (∀ s ∈ Icc u uC, HasDerivWithinAt thetaB
      (-coeffB s*thetaB s + sourceB s) (Icc u uC) s) →
    (∀ s ∈ Icc u uC, 0 ≤ K s ∧ K s ≤ 1) ∧
    diff u = K uC*diff uC - ∫ s in u..uC, K s*source s := by
  intro coeffE diff source K hsource hE hB
  apply retained_second_scalar_transport hu hL hr hrV hrU hg hR hRV hsource
  intro s hs
  change HasDerivWithinAt diff (-coeffE s*diff s+source s) (Icc u uC) s
  convert (hE s hs).sub ((hB s hs).const_mul (1-eps)) using 1
  dsimp only [diff,source]
  ring

end CriticalCollapse.RiiEps
