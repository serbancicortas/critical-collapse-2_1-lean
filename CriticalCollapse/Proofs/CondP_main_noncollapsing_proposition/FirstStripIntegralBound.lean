module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIIntegralOrder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull Geom LocRi191 Elem NCData B0 B0x287

set_option autoImplicit false

/-- The actual first-strip width in the paper coordinate converts the
pointwise majorant into an error of strictly higher incoming order than
the Region I signed margin. No lower bound on the seam label is needed. -/
theorem mainNoncollapsing_firstStripIntegralBound {h s x a M K ε : ℝ}
    (hhs : h ≤ s) (hs : s < 0) (hx : 0 < x) (ha : a < 1) (hM : 0 ≤ M)
    (hK : 0 < K) (he : 0 ≤ ε) (hwidth : -h ≤ K*x^2)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc h s))
    (hF : ∀ z ∈ Icc h s, f z ≤ M*ε*x^(a+1-(1-a)/2)*|z|^(-a)) :
    (∫ z in h..s, f z) ≤ (M*K^(1-a)/(1-a))*ε*x^(2+(1-a)/2) := by
  let Q := M*ε*x^(a+1-(1-a)/2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hh := hhs.trans_lt hs
  have hpow : ContinuousOn (fun z : ℝ => |z|^(-a)) (Icc h s) :=
    fun z hz => (Real.continuousAt_rpow_const _ _ (Or.inl (abs_pos.mpr (hz.2.trans_lt hs).ne).ne')).comp_continuousWithinAt continuous_abs.continuousWithinAt
  have H := intervalIntegral.integral_mono_on (μ := volume) hhs (hc.intervalIntegrable_of_Icc hhs)
    ((continuousOn_const.mul hpow).intervalIntegrable_of_Icc hhs) hF
  change (∫ z in h..s, f z) ≤ ∫ z in h..s, Q*|z|^(-a) at H
  rw [intervalIntegral.integral_const_mul] at H
  have kernel : (∫ z in h..s, |z|^(-a)) ≤ (-h)^(1-a)/(1-a) := by
    have hc : (∫ z in h..s, |z|^(-a)) = ∫ z in h..s, (-z)^(-a) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hhs] at hz
      change |z|^(-a) = (-z)^(-a)
      rw [abs_of_neg (hz.2.trans_lt hs)]
    rw [hc, intervalIntegral.integral_comp_neg (f := fun z : ℝ => z^(-a)),
      integral_rpow (Or.inl (show -1 < -a by linarith)),show -a+1 = 1-a by ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (neg_pos.mpr hs).le _)) (sub_pos.mpr ha).le
  have h' := Real.rpow_le_rpow (neg_pos.mpr hh).le hwidth (sub_pos.mpr ha).le
  rw [Real.mul_rpow hK.le (sq_nonneg x),← Real.rpow_two x,← Real.rpow_mul hx.le] at h'
  calc
    _ ≤ Q*((-h)^(1-a)/(1-a)) := H.trans (mul_le_mul_of_nonneg_left kernel hQ)
    _ ≤ Q*((K^(1-a)*x^(2*(1-a)))/(1-a)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h' (sub_pos.mpr ha).le) hQ
    _ = _ := by
      dsimp only [Q]
      rw [show 2+(1-a)/2 = (a+1-(1-a)/2)+2*(1-a) by ring,Real.rpow_add hx]
      ring

end CriticalCollapse.Cond
