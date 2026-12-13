module

public import CriticalCollapse.Proofs.MiscBGB.StripCalculus
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- IIF-R logarithmic integration (II-F-CLOSE section 3.2, E4):
the logarithmic singularity is integrable with no loss at the inner
endpoint. This truncated version applies directly to every source
segment with 0<w<=b<=1. -/
theorem firstStrip_log_integral {w b ell : ℝ}
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1) (hl : 0 ≤ ell) :
    (∫ t in w..b, ell - Real.log t) ≤ b * (ell + 1 - Real.log b) := by
  have hlog : IntervalIntegrable Real.log volume w b := intervalIntegrable_log'
  rw [integral_sub intervalIntegrable_const hlog, intervalIntegral.integral_const, integral_log]
  simp only [smul_eq_mul]
  have hlw : Real.log w ≤ 0 := Real.log_nonpos hw.le (hwb.trans hb)
  nlinarith only [mul_nonneg hw.le (by linarith only [hl, hlw] : 0 ≤ ell + 1 - Real.log w)]

/-- IIF-R weighted logarithmic integration (II-F-CLOSE section 3.2):
freezing the nonnegative polynomial weight at b bounds its entire
integral by (X*b+b^(k+1)) times the same boundary logarithm. -/
theorem firstStrip_weighted_log_integral {w b ell X : ℝ} (k : ℕ)
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1) (hl : 0 ≤ ell) (hX : 0 ≤ X) :
    (∫ t in w..b, (X + t ^ k) * (ell - Real.log t)) ≤
      (X * b + b ^ (k + 1)) * (ell + 1 - Real.log b) := by
  have hb0 : 0 ≤ b := (hw.trans_le hwb).le
  have hlog : ContinuousOn Real.log (Icc w b) :=
    Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt (hw.trans_le hx.1))
  have hf : ContinuousOn (fun t : ℝ => (X + t ^ k) * (ell - Real.log t)) (Icc w b) :=
    (continuousOn_const.add (continuousOn_id.pow k)).mul (continuousOn_const.sub hlog)
  have hg : ContinuousOn (fun t : ℝ => (X + b ^ k) * (ell - Real.log t)) (Icc w b) :=
    continuousOn_const.mul (continuousOn_const.sub hlog)
  calc
    _ ≤ ∫ t in w..b, (X + b ^ k) * (ell - Real.log t) := by
      apply integral_mono_on hwb (hf.intervalIntegrable_of_Icc hwb) (hg.intervalIntegrable_of_Icc hwb)
      intro t ht
      have ht0 : 0 < t := hw.trans_le ht.1
      have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht0.le (ht.2.trans hb)
      exact mul_le_mul_of_nonneg_right
        (add_le_add_right (pow_le_pow_left₀ ht0.le ht.2 k) X) (by linarith only [hl, hlogt])
    _ = (X + b ^ k) * ∫ t in w..b, ell - Real.log t := integral_const_mul _ _
    _ ≤ (X + b ^ k) * (b * (ell + 1 - Real.log b)) :=
      mul_le_mul_of_nonneg_left (firstStrip_log_integral hw hwb hb hl) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- IIF-R transport integration (II-F-CLOSE sections 3.2-3.3):
a field whose outgoing derivative has the exact logarithmic source
majorant varies by its integrable weight. The conclusion retains no
logarithm of the inner endpoint w. -/
theorem firstStrip_weighted_variation {w b ell X K : ℝ} {f df : ℝ → ℝ}
    (k : ℕ) (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hl : 0 ≤ ell) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hf : ContinuousOn f (Icc w b))
    (hdf : ∀ x ∈ Ioo w b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hint : IntervalIntegrable df volume w b)
    (hbound : ∀ x ∈ Icc w b, |df x| ≤ K * ((X + x ^ k) * (ell - Real.log x))) :
    |f w| ≤ |f b| + K * (X * b + b ^ (k + 1)) * (ell + 1 - Real.log b) := by
  have hlog : ContinuousOn Real.log (Icc w b) :=
    Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt (hw.trans_le hx.1))
  have hweight : ContinuousOn (fun t : ℝ => (X + t ^ k) * (ell - Real.log t)) (Icc w b) :=
    (continuousOn_const.add (continuousOn_id.pow k)).mul (continuousOn_const.sub hlog)
  have hvar := variation_le_integral hwb hf hdf hint
  have htri := abs_add_le (f w - f b) (f b)
  rw [sub_add_cancel, abs_sub_comm] at htri
  have hi : (∫ x in w..b, |df x|) ≤ K * (X * b + b ^ (k + 1)) *
      (ell + 1 - Real.log b) := by
    calc
      _ ≤ ∫ x in w..b, K * ((X + x ^ k) * (ell - Real.log x)) :=
        integral_mono_on hwb hint.abs
          ((continuousOn_const.mul hweight).intervalIntegrable_of_Icc hwb) hbound
      _ = K * ∫ x in w..b, (X + x ^ k) * (ell - Real.log x) := integral_const_mul _ _
      _ ≤ K * ((X * b + b ^ (k + 1)) * (ell + 1 - Real.log b)) :=
        mul_le_mul_of_nonneg_left (firstStrip_weighted_log_integral k hw hwb hb hl hX) hK
      _ = _ := by ring
  linarith only [htri, hvar, hi]

/-- IIF-R f1 analytic step (II-F-CLOSE section 3.2): the exact
source derivative weight, cubic curve data, outgoing-width power and
boundary-log comparison imply the sharp radius error. Constants are
explicit and no small-radius estimate is assumed as a proof step. -/
theorem iifR_radius_from_weighted_derivative {n : ℕ} (hn : 1 ≤ n)
    {w b U a theta eps D K H Z : ℝ} {f df : ℝ → ℝ}
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : a ≤ 1)
    (ht : 0 < theta) (ht1 : theta ≤ 1) (he : 0 ≤ eps)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hWidth : b ^ (2 * n) ≤ Z * U ^ (a + 2))
    (hLog : 1 - Real.log b ≤ H * (1 + Real.log (1 / U)))
    (hf : ContinuousOn f (Icc w b))
    (hdf : ∀ x ∈ Ioo w b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hint : IntervalIntegrable df volume w b)
    (hData : |f b| ≤ D * eps * U ^ (3 : ℝ))
    (hbound : ∀ x ∈ Icc w b, |df x| ≤ K * eps *
      ((U ^ (a + 2) + x ^ (2 * n - 1)) * (1 + Real.log (1 / U) - Real.log x))) :
    |f w| ≤ (D + K * (1 + Z) * (1 + H)) * theta⁻¹ * eps * U ^ (a + 2 - theta) := by
  let ell := 1 + Real.log (1 / U)
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hU).2 hU1)
    dsimp only [ell]
    linarith only [hh]
  have hell0 : 0 ≤ ell := by linarith only [hell]
  have hvar := firstStrip_weighted_variation (2 * n - 1) hw hwb hb hell0
    (by positivity : 0 ≤ U ^ (a + 2)) (mul_nonneg hK he) hf hdf hint hbound
  have hk : 2 * n - 1 + 1 = 2 * n := by omega
  rw [hk] at hvar
  have hweight : U ^ (a + 2) * b + b ^ (2 * n) ≤ (1 + Z) * U ^ (a + 2) := by
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ U ^ (a + 2))
    nlinarith only [hh, hWidth]
  have hlog : ell + 1 - Real.log b ≤ (1 + H) * ell := by
    change 1 - Real.log b ≤ H * ell at hLog
    linarith only [hLog]
  have hlog0 : 0 ≤ ell + 1 - Real.log b := by
    have hb0 : 0 < b := hw.trans_le hwb
    have hbLog := Real.log_nonpos hb0.le hb
    linarith only [hell0, hbLog]
  have hellBound : ell ≤ theta⁻¹ * U ^ (-theta) := by
    have hh := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hU) ht ht1
    simpa only [ell, one_div, Real.inv_rpow hU.le, Real.rpow_neg hU.le] using hh
  have hTheta : 1 ≤ theta⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) ht).2 ht1
  have hCubic : U ^ (3 : ℝ) ≤ theta⁻¹ * U ^ (a + 2 - theta) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha, ht] : a + 2 - theta ≤ 3)
    exact hh.trans (le_mul_of_one_le_left (by positivity) hTheta)
  have hData' := hData.trans (mul_le_mul_of_nonneg_left hCubic (mul_nonneg hD he))
  have hbulk : K * eps * (U ^ (a + 2) * b + b ^ (2 * n)) * (ell + 1 - Real.log b) ≤
      (K * (1 + Z) * (1 + H)) * theta⁻¹ * eps * U ^ (a + 2 - theta) := by
    calc
      _ ≤ K * eps * ((1 + Z) * U ^ (a + 2)) * ((1 + H) * ell) := by gcongr
      _ ≤ K * eps * ((1 + Z) * U ^ (a + 2)) * ((1 + H) * (theta⁻¹ * U ^ (-theta))) := by gcongr
      _ = _ := by
        have hh : U ^ (a + 2) * U ^ (-theta) = U ^ (a + 2 - theta) := by
          rw [← Real.rpow_add hU]
          congr 1
        calc
          _ = (K * (1 + Z) * (1 + H)) * theta⁻¹ * eps * (U ^ (a + 2) * U ^ (-theta)) := by ring
          _ = _ := by rw [hh]
  linarith only [hvar, hData', hbulk]

/-- IIF-R f2 analytic step (II-F-CLOSE section 3.3): the wave-source
majorant integrates across the actual strip width and gives the sharp
partial-u radius error. The width exponent condition is the source
inequality a+1+beta >= 2; no outgoing-coordinate loss survives. -/
theorem iifR_uRadius_from_weighted_derivative
    {w b U a beta theta eps D K H Z : ℝ} {f df : ℝ → ℝ}
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (hExponent : 2 ≤ a + 1 + beta)
    (ht : 0 < theta) (ht1 : theta ≤ 1) (he : 0 ≤ eps)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hWidth : b ≤ Z * U ^ beta)
    (hLog : 1 - Real.log b ≤ H * (1 + Real.log (1 / U)))
    (hf : ContinuousOn f (Icc w b))
    (hdf : ∀ x ∈ Ioo w b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hint : IntervalIntegrable df volume w b)
    (hData : |f b| ≤ D * eps * U ^ (2 : ℝ))
    (hbound : ∀ x ∈ Icc w b, |df x| ≤ K * eps * U ^ (a + 1) *
      (1 + Real.log (1 / U) - Real.log x)) :
    |f w| ≤ (D + K * Z * (1 + H)) * theta⁻¹ * eps * U ^ (2 - theta) := by
  let ell := 1 + Real.log (1 / U)
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hU).2 hU1)
    dsimp only [ell]
    linarith only [hh]
  have hell0 : 0 ≤ ell := by linarith only [hell]
  have hbound' : ∀ x ∈ Icc w b, |df x| ≤ (K * eps * U ^ (a + 1)) *
      ((0 + x ^ (0 : ℕ)) * (ell - Real.log x)) := by
    intro x hx
    simpa only [pow_zero, zero_add, one_mul] using hbound x hx
  have hvar := firstStrip_weighted_variation 0 hw hwb hb hell0 le_rfl
    (by positivity : 0 ≤ K * eps * U ^ (a + 1)) hf hdf hint hbound'
  simp only [zero_mul, zero_add, pow_one] at hvar
  have hweight : U ^ (a + 1) * b ≤ Z * U ^ (2 : ℝ) := by
    calc
      _ ≤ U ^ (a + 1) * (Z * U ^ beta) := mul_le_mul_of_nonneg_left hWidth (by positivity)
      _ = Z * U ^ (a + 1 + beta) := by
        rw [Real.rpow_add hU (a + 1) beta]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 hExponent) hZ
  have hlog : ell + 1 - Real.log b ≤ (1 + H) * ell := by
    change 1 - Real.log b ≤ H * ell at hLog
    linarith only [hLog]
  have hlog0 : 0 ≤ ell + 1 - Real.log b := by
    have hbLog := Real.log_nonpos (hw.trans_le hwb).le hb
    linarith only [hell0, hbLog]
  have hellBound : ell ≤ theta⁻¹ * U ^ (-theta) := by
    have hh := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hU) ht ht1
    simpa only [ell, one_div, Real.inv_rpow hU.le, Real.rpow_neg hU.le] using hh
  have hTheta : 1 ≤ theta⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) ht).2 ht1
  have hData' : |f b| ≤ D * eps * (theta⁻¹ * U ^ (2 - theta)) := by
    apply hData.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD he)
    exact (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ht] : 2 - theta ≤ 2)).trans
      (le_mul_of_one_le_left (by positivity) hTheta)
  have hbulk : K * eps * U ^ (a + 1) * b * (ell + 1 - Real.log b) ≤
      (K * Z * (1 + H)) * theta⁻¹ * eps * U ^ (2 - theta) := by
    calc
      _ = K * eps * (U ^ (a + 1) * b) * (ell + 1 - Real.log b) := by ring
      _ ≤ K * eps * (Z * U ^ (2 : ℝ)) * ((1 + H) * ell) := by gcongr
      _ ≤ K * eps * (Z * U ^ (2 : ℝ)) * ((1 + H) * (theta⁻¹ * U ^ (-theta))) := by gcongr
      _ = _ := by
        have hh : U ^ (2 : ℝ) * U ^ (-theta) = U ^ (2 - theta) := by
          rw [← Real.rpow_add hU]
          congr 1
        calc
          _ = (K * Z * (1 + H)) * theta⁻¹ * eps * (U ^ (2 : ℝ) * U ^ (-theta)) := by ring
          _ = _ := by rw [hh]
  linarith only [hvar, hData', hbulk]

end CriticalCollapse.MiscBGB
