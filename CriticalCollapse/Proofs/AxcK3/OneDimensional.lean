module

public import CriticalCollapse.Proofs.AxcK3.Carriers

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.270):
the derivative of a nonnegative square-root profile is integrable, including
at a zero endpoint, and integrates to the endpoint difference. -/
theorem gtAxc_sqrt_weight_integral {L : ℝ} (hL : 0 ≤ L) {R R' : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t) :
    IntervalIntegrable (fun t => R' t / (2 * Real.sqrt (R t))) volume 0 L ∧
    (∫ t in (0 : ℝ)..L, R' t / (2 * Real.sqrt (R t))) =
      Real.sqrt (R L) - Real.sqrt (R 0) := by
  have hs : ContinuousOn (fun t => Real.sqrt (R t)) (Icc 0 L) := hc.sqrt
  have hsd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => Real.sqrt (R t))
      (R' t / (2 * Real.sqrt (R t))) t := by
    intro t ht
    exact (hd t ht).sqrt (ne_of_gt (hR t ht))
  have hi : IntervalIntegrable (fun t => R' t / (2 * Real.sqrt (R t))) volume 0 L := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hL] using hs
    · simpa only [min_eq_left hL, max_eq_right hL] using hsd
    · simpa only [min_eq_left hL, max_eq_right hL] using
        (fun t ht => div_nonneg (hR' t ht) (by positivity) :
          ∀ t ∈ Ioo 0 L, 0 ≤ R' t / (2 * Real.sqrt (R t)))
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hs hsd hi⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.270):
a continuous interior integrand dominated by a multiple of the square-root
derivative converges absolutely and obeys the endpoint-difference estimate. -/
theorem gtAxc_dominated_sqrt_integral {L M : ℝ} (hL : 0 ≤ L) {R R' f : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hb : ∀ t ∈ Ioo 0 L, |f t| ≤ M * (R' t / (2 * Real.sqrt (R t)))) :
    IntervalIntegrable f volume 0 L ∧
      |∫ t in (0 : ℝ)..L, f t| ≤ M * (Real.sqrt (R L) - Real.sqrt (R 0)) := by
  obtain ⟨hi, he⟩ := gtAxc_sqrt_weight_integral hL hc hd hR hR'
  have hiM := hi.const_mul M
  have hif : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
    have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).1 hiM
    apply hg.mono' hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ht
  refine ⟨hif, ?_⟩
  calc
    |∫ t in (0 : ℝ)..L, f t| ≤ ∫ t in (0 : ℝ)..L, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ t in (0 : ℝ)..L, M * (R' t / (2 * Real.sqrt (R t))) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hL hif.abs hiM hb
    _ = M * (Real.sqrt (R L) - Real.sqrt (R 0)) := by
      rw [intervalIntegral.integral_const_mul, he]

end CriticalCollapse.AxcK3Verified
