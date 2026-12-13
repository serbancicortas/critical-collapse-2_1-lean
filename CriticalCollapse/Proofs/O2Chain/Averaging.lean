module

public import CriticalCollapse.Proofs.O2Chain.LogBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-M2, logarithm helper (RR-O2 §5.1): on a bounded
positive logarithmic range, the logarithm has Lipschitz constant `exp S`. -/
theorem o2M2_logDifference (R S : ℝ) (hS : 0 ≤ S)
    (hR : R ∈ Icc (Real.exp (-S)) (Real.exp S)) :
    |Real.log R| ≤ Real.exp S * |R - 1| := by
  have hderiv (t : ℝ) (ht : t ∈ Icc (Real.exp (-S)) (Real.exp S)) :
      HasDerivWithinAt Real.log t⁻¹ (Icc (Real.exp (-S)) (Real.exp S)) t :=
    (Real.hasDerivAt_log ((Real.exp_pos (-S)).trans_le ht.1).ne').hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (Real.exp (-S)) (Real.exp S)) :
      ‖t⁻¹‖ ≤ Real.exp S := by
    have ht0 : 0 < t := (Real.exp_pos (-S)).trans_le ht.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), inv_le_iff_one_le_mul₀ ht0]
    have he : Real.exp S * Real.exp (-S) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos S).le]
  have h1 : (1 : ℝ) ∈ Icc (Real.exp (-S)) (Real.exp S) :=
    ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp_iff.mpr hS⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc _ _) h1 hR
  simpa only [Real.log_one, sub_zero, Real.norm_eq_abs] using h

/-- Graph nodes O2-M2 and O2-A3, averaging helper (RR-O2 §5.1, §6.2):
the logarithm of a normalized weighted exponential average is bounded by
`exp(2S)` times the weighted average of the absolute exponent perturbation.
The source concentration estimate for its particular power weight remains a
separate obligation; it is not assumed to be the desired final node estimate. -/
theorem o2M2_weightedLogAverage
    {a b S : ℝ} (hab : a ≤ b) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t) (hS : 0 ≤ S)
    (hfS : ∀ t ∈ Icc a b, |f t| ≤ S) (hW : 0 < ∫ t in a..b, w t) :
    |Real.log ((∫ t in a..b, w t * Real.exp (f t)) / (∫ t in a..b, w t))| ≤
      Real.exp (2 * S) * ((∫ t in a..b, w t * |f t|) / (∫ t in a..b, w t)) := by
  have hiw : IntervalIntegrable w volume a b := hw.intervalIntegrable_of_Icc hab
  have hiN : IntervalIntegrable (fun t => w t * Real.exp (f t)) volume a b :=
    (hw.mul (Real.continuous_exp.comp_continuousOn hf)).intervalIntegrable_of_Icc hab
  have hiA : IntervalIntegrable (fun t => w t * |f t|) volume a b :=
    (hw.mul hf.abs).intervalIntegrable_of_Icc hab
  have hLo : Real.exp (-S) * (∫ t in a..b, w t) ≤ ∫ t in a..b, w t * Real.exp (f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hiw.const_mul _) hiN
    intro t ht
    calc
      _ = w t * Real.exp (-S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hfS t ht)).1) (hw0 t ht)
  have hHi : (∫ t in a..b, w t * Real.exp (f t)) ≤ Real.exp S * (∫ t in a..b, w t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hiN (hiw.const_mul _)
    intro t ht
    calc
      _ ≤ w t * Real.exp S :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hfS t ht)).2) (hw0 t ht)
      _ = _ := by ring
  have hR := o2M2_logDifference
    ((∫ t in a..b, w t * Real.exp (f t)) / (∫ t in a..b, w t)) S hS
    ⟨(le_div_iff₀ hW).mpr hLo, (div_le_iff₀ hW).mpr hHi⟩
  have hiDiff : IntervalIntegrable (fun t => w t * (Real.exp (f t) - 1)) volume a b := by
    simpa only [mul_sub, mul_one] using hiN.sub hiw
  have hDiff : |(∫ t in a..b, w t * Real.exp (f t)) / (∫ t in a..b, w t) - 1| ≤
      Real.exp S * ((∫ t in a..b, w t * |f t|) / (∫ t in a..b, w t)) := by
    have hsub : (∫ t in a..b, w t * Real.exp (f t)) / (∫ t in a..b, w t) - 1 =
        (∫ t in a..b, w t * (Real.exp (f t) - 1)) / (∫ t in a..b, w t) := by
      simp_rw [mul_sub, mul_one]
      rw [intervalIntegral.integral_sub hiN hiw]
      field_simp
    rw [hsub, abs_div, abs_of_pos hW]
    calc
      _ ≤ (∫ t in a..b, |w t * (Real.exp (f t) - 1)|) / (∫ t in a..b, w t) := by
        gcongr
        exact intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ (∫ t in a..b, Real.exp S * (w t * |f t|)) / (∫ t in a..b, w t) := by
        gcongr
        apply intervalIntegral.integral_mono_on hab hiDiff.abs (hiA.const_mul _)
        intro t ht
        rw [abs_mul, abs_of_nonneg (hw0 t ht)]
        have h := mul_le_mul_of_nonneg_left (o2M2_expDifference (f t) S hS (hfS t ht)) (hw0 t ht)
        nlinarith only [h]
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  calc
    _ ≤ Real.exp S * |(∫ t in a..b, w t * Real.exp (f t)) / (∫ t in a..b, w t) - 1| := hR
    _ ≤ Real.exp S * (Real.exp S * ((∫ t in a..b, w t * |f t|) / (∫ t in a..b, w t))) := by
      gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show S + S = 2 * S by ring]

end CriticalCollapse.O2Chain
