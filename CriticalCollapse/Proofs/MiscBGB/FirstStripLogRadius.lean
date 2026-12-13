module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripIntegration

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- Graph node IIF-R, proof step (II-F-CLOSE section 3.2 before
absorbing the logarithm): integrate the source outgoing majorant while
retaining the logarithmic factor. This stronger intermediate controls
the relative radius error used by both mixed wave equations. -/
theorem iifR_radius_log_from_weighted_derivative {n : ℕ} (hn : 1 ≤ n)
    {w b U a eps D K H Z : ℝ} {f df : ℝ → ℝ}
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : a ≤ 1) (he : 0 ≤ eps)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (hWidth : b ^ (2 * n) ≤ Z * U ^ (a + 2))
    (hLog : 1 - Real.log b ≤ H * (1 + Real.log (1 / U)))
    (hf : ContinuousOn f (Icc w b))
    (hdf : ∀ x ∈ Ioo w b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hint : IntervalIntegrable df volume w b)
    (hData : |f b| ≤ D * eps * U ^ (3 : ℝ))
    (hbound : ∀ x ∈ Icc w b, |df x| ≤ K * eps *
      ((U ^ (a + 2) + x ^ (2 * n - 1)) * (1 + Real.log (1 / U) - Real.log x))) :
    |f w| ≤ (D + K * (1 + Z) * (1 + H)) * eps *
      (1 + Real.log (1 / U)) * U ^ (a + 2) := by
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
    have hh := Real.log_nonpos (hw.trans_le hwb).le hb
    linarith only [hell0, hh]
  have hpow : U ^ (3 : ℝ) ≤ U ^ (a + 2) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha])
  have hdata : |f b| ≤ D * eps * ell * U ^ (a + 2) := by
    calc
      _ ≤ D * eps * U ^ (a + 2) :=
        hData.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hD he))
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hell
          (by positivity : 0 ≤ D * eps * U ^ (a + 2))
        nlinarith only [hh]
  have hbulk : K * eps * (U ^ (a + 2) * b + b ^ (2 * n)) * (ell + 1 - Real.log b) ≤
      (K * (1 + Z) * (1 + H)) * eps * ell * U ^ (a + 2) := by
    calc
      _ ≤ K * eps * ((1 + Z) * U ^ (a + 2)) * ((1 + H) * ell) := by gcongr
      _ = _ := by ring
  change |f w| ≤ (D + K * (1 + Z) * (1 + H)) * eps * ell * U ^ (a + 2)
  nlinarith only [hvar, hdata, hbulk]

/-- Graph node IIF-R, relative-radius proof step (II-F-CLOSE sections
3.2--3.4): the preceding logarithmic integral and S1's lower radius
bound give the required relative error with a point-independent
coefficient. There is no assumed relative-radius estimate. -/
theorem iifR_relativeRadius_log_from_weighted_derivative {n : ℕ} (hn : 1 ≤ n)
    {w b U a eps D K H Z r : ℝ} {f df : ℝ → ℝ}
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ha0 : 0 ≤ a + 1) (ha : a ≤ 1) (he : 0 ≤ eps)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hr : U / 3 ≤ r)
    (hWidth : b ^ (2 * n) ≤ Z * U ^ (a + 2))
    (hLog : 1 - Real.log b ≤ H * (1 + Real.log (1 / U)))
    (hf : ContinuousOn f (Icc w b))
    (hdf : ∀ x ∈ Ioo w b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hint : IntervalIntegrable df volume w b)
    (hData : |f b| ≤ D * eps * U ^ (3 : ℝ))
    (hbound : ∀ x ∈ Icc w b, |df x| ≤ K * eps *
      ((U ^ (a + 2) + x ^ (2 * n - 1)) * (1 + Real.log (1 / U) - Real.log x))) :
    |f w / r| ≤ (3 * (D + K * (1 + Z) * (1 + H))) * eps *
      (1 + Real.log (1 / U)) * U ^ (a + 1) ∧
    |f w / r| ≤ (3 * (D + K * (1 + Z) * (1 + H))) * eps *
      (1 + Real.log (1 / U)) := by
  let C := D + K * (1 + Z) * (1 + H)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr0 : 0 < r := (by positivity : 0 < U / 3).trans_le hr
  have hell : 0 ≤ 1 + Real.log (1 / U) := by
    have hh := Real.log_nonneg ((one_le_div hU).2 hU1)
    linarith only [hh]
  have hbound' := iifR_radius_log_from_weighted_derivative hn hw hwb hb hU hU1 ha he
    hD hK hZ hWidth hLog hf hdf hint hData hbound
  have hsharp : |f w / r| ≤ (3 * C) * eps * (1 + Real.log (1 / U)) * U ^ (a + 1) := by
    rw [abs_div, abs_of_pos hr0]
    apply (div_le_iff₀ hr0).2
    have hprod := mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ (3 * C) * eps * (1 + Real.log (1 / U)) * U ^ (a + 1))
    have hpow : U ^ (a + 2) = U ^ (a + 1) * U := by
      rw [← Real.rpow_add_one hU.ne']
      congr 1
      ring
    rw [hpow] at hbound'
    change |f w| ≤ _ at hbound'
    nlinarith only [hprod, hbound']
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hh := Real.rpow_le_one hU.le hU1 ha0
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (3 * C) * eps * (1 + Real.log (1 / U)))

end CriticalCollapse.MiscBGB
