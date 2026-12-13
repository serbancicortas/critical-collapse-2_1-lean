module

public import CriticalCollapse.Proofs.O2Chain.Averaging
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph nodes O2-M2 and O2-A3, concentration calculation (RR-O2 §5.1,
L.241–248): the first logarithmic moment of the power weight has an exact
endpoint formula on every positive interval, including a short terminal interval. -/
theorem o2M2_powerLogMoment {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (p + 1) * (∫ s in a..b, s ^ p * (Real.log b - Real.log s)) =
      (∫ s in a..b, s ^ p) - a ^ (p + 1) * (Real.log b - Real.log a) := by
  have hpcont : ContinuousOn (fun s : ℝ => s ^ p) (Icc a b) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hlcont : ContinuousOn (fun s : ℝ => Real.log b - Real.log s) (Icc a b) :=
    continuousOn_const.sub (continuousOn_id.log (fun s hs => (ha.trans_le hs.1).ne'))
  have hiP : IntervalIntegrable (fun s : ℝ => s ^ p) volume a b :=
    hpcont.intervalIntegrable_of_Icc hab
  have hiM : IntervalIntegrable (fun s : ℝ => s ^ p * (Real.log b - Real.log s))
      volume a b := (hpcont.mul hlcont).intervalIntegrable_of_Icc hab
  have hderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun s : ℝ => s ^ (p + 1) * (Real.log b - Real.log s))
        ((p + 1) * (s ^ p * (Real.log b - Real.log s)) - s ^ p) s := by
    have hs0 : 0 < s := ha.trans_le hs.1
    have hp := (Real.hasDerivAt_rpow_const (x := s) (p := p + 1) (Or.inl hs0.ne')).mul
      ((hasDerivAt_const s (Real.log b)).sub (Real.hasDerivAt_log hs0.ne'))
    dsimp only [Pi.sub_apply] at hp
    convert hp using 1
    rw [show p + 1 - 1 = p by ring, Real.rpow_add hs0, Real.rpow_one]
    field_simp
    <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv s (by simpa only [uIcc_of_le hab] using hs))
    ((hiM.const_mul (p + 1)).sub hiP)
  rw [intervalIntegral.integral_sub (hiM.const_mul _) hiP,
    intervalIntegral.integral_const_mul] at hFTC
  simp only [sub_self, mul_zero, zero_sub] at hFTC
  linarith

/-- Graph nodes O2-M2 and O2-A3, concentration bound (RR-O2 §5.1,
L.241–248): the power-weighted logarithmic distance from the upper endpoint
has mean at most `1/(p+1)`, uniformly in both endpoints. -/
theorem o2M2_powerLogMoment_le {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : -1 < p) :
    (∫ s in a..b, s ^ p * (Real.log b - Real.log s)) ≤
      (∫ s in a..b, s ^ p) / (p + 1) := by
  have hlog : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha hab)
  apply (le_div_iff₀ (by linarith : 0 < p + 1)).mpr
  have h := o2M2_powerLogMoment (p := p) ha hab
  have hnonneg : 0 ≤ a ^ (p + 1) * (Real.log b - Real.log a) := by positivity
  nlinarith

/-- Graph nodes O2-M2 and O2-A3, concentration transfer (RR-O2 §5.1,
L.241–248): comparability to a power transfers the bounded logarithmic
moment with a constant depending only on the two comparison constants. -/
theorem o2M2_comparableLogMoment {a b p c C : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : -1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ContinuousOn w (Icc a b))
    (hlo : ∀ s ∈ Icc a b, c * s ^ p ≤ w s)
    (hhi : ∀ s ∈ Icc a b, w s ≤ C * s ^ p) :
    (∫ s in a..b, w s * (Real.log b - Real.log s)) ≤
      (C / c / (p + 1)) * (∫ s in a..b, w s) := by
  have hd : 0 < p + 1 := by linarith
  have hpcont : ContinuousOn (fun s : ℝ => s ^ p) (Icc a b) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hlcont : ContinuousOn (fun s : ℝ => Real.log b - Real.log s) (Icc a b) :=
    continuousOn_const.sub (continuousOn_id.log (fun s hs => (ha.trans_le hs.1).ne'))
  have hiP : IntervalIntegrable (fun s : ℝ => s ^ p) volume a b :=
    hpcont.intervalIntegrable_of_Icc hab
  have hiM : IntervalIntegrable (fun s : ℝ => s ^ p * (Real.log b - Real.log s))
      volume a b := (hpcont.mul hlcont).intervalIntegrable_of_Icc hab
  have hmass : c * (∫ s in a..b, s ^ p) ≤ ∫ s in a..b, w s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (hiP.const_mul c)
      (hw.intervalIntegrable_of_Icc hab) hlo
  have hmoment : (∫ s in a..b, w s * (Real.log b - Real.log s)) ≤
      C * (∫ s in a..b, s ^ p * (Real.log b - Real.log s)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      ((hw.mul hlcont).intervalIntegrable_of_Icc hab) (hiM.const_mul C)
    intro s hs
    have hlog : 0 ≤ Real.log b - Real.log s :=
      sub_nonneg.mpr (Real.log_le_log (ha.trans_le hs.1) hs.2)
    calc
      _ ≤ (C * s ^ p) * (Real.log b - Real.log s) :=
        mul_le_mul_of_nonneg_right (hhi s hs) hlog
      _ = _ := by ring
  calc
    _ ≤ C * (∫ s in a..b, s ^ p * (Real.log b - Real.log s)) := hmoment
    _ ≤ C * ((∫ s in a..b, s ^ p) / (p + 1)) :=
      mul_le_mul_of_nonneg_left (o2M2_powerLogMoment_le ha hab hp) hC
    _ = (C / c / (p + 1)) * (c * (∫ s in a..b, s ^ p)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- Graph nodes O2-M2 and O2-A3, normalized concentration (RR-O2 §5.1,
L.241–248): for a positive weight comparable to `s^p`, the average of
`1+log(1/s)` is bounded by its value at the upper endpoint plus a fixed constant.
The comparison constants and `p` are independent of the two endpoints. -/
theorem o2M2_logConcentration {a b p c C : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hp : -1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ContinuousOn w (Icc a b))
    (hlo : ∀ s ∈ Icc a b, c * s ^ p ≤ w s)
    (hhi : ∀ s ∈ Icc a b, w s ≤ C * s ^ p) :
    0 < (∫ s in a..b, w s) ∧
      ((∫ s in a..b, w s * (1 + Real.log (1 / s))) / (∫ s in a..b, w s)) ≤
        1 + Real.log (1 / b) + C / c / (p + 1) := by
  have hwpos (s : ℝ) (hs : s ∈ Icc a b) : 0 < w s :=
    (mul_pos hc (Real.rpow_pos_of_pos (ha.trans_le hs.1) p)).trans_le (hlo s hs)
  have hW : 0 < (∫ s in a..b, w s) :=
    intervalIntegral.integral_pos hab hw
      (fun s hs => (hwpos s (Ioc_subset_Icc_self hs)).le)
      ⟨a, ⟨le_rfl, hab.le⟩, hwpos a ⟨le_rfl, hab.le⟩⟩
  refine ⟨hW, (div_le_iff₀ hW).mpr ?_⟩
  have hlcont : ContinuousOn (fun s : ℝ => Real.log b - Real.log s) (Icc a b) :=
    continuousOn_const.sub (continuousOn_id.log (fun s hs => (ha.trans_le hs.1).ne'))
  have hiW : IntervalIntegrable w volume a b := hw.intervalIntegrable_of_Icc hab.le
  have hiL : IntervalIntegrable (fun s => w s * (Real.log b - Real.log s)) volume a b :=
    (hw.mul hlcont).intervalIntegrable_of_Icc hab.le
  have hsplit : (∫ s in a..b, w s * (1 + Real.log (1 / s))) =
      (1 + Real.log (1 / b)) * (∫ s in a..b, w s) +
        (∫ s in a..b, w s * (Real.log b - Real.log s)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hiW.const_mul _) hiL]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [one_div, Real.log_inv]
    ring
  rw [hsplit]
  have h := o2M2_comparableLogMoment ha hab.le hp hc hC hw hlo hhi
  nlinarith only [h]

/-- Graph nodes O2-M2 and O2-A3, exponential-average concentration
(RR-O2 §5.1, L.232–253; §6.2): an exponent bounded by `A ε ell_s` has a
normalized exponential average with logarithm `O(ε ell_b)`. The range cutoff
is imposed at the lower endpoint, and the estimate is uniform in both endpoints. -/
theorem o2M2_concentratedLogAverage {a b p c C A ε S : ℝ} {w f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1) (hp : -1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hlo : ∀ s ∈ Icc a b, c * s ^ p ≤ w s)
    (hhi : ∀ s ∈ Icc a b, w s ≤ C * s ^ p)
    (hfbound : ∀ s ∈ Icc a b, |f s| ≤ A * ε * (1 + Real.log (1 / s)))
    (hcutoff : A * ε * (1 + Real.log (1 / a)) ≤ S) :
    |Real.log ((∫ s in a..b, w s * Real.exp (f s)) / (∫ s in a..b, w s))| ≤
      Real.exp (2 * S) * A * ε * (1 + C / c / (p + 1)) *
        (1 + Real.log (1 / b)) := by
  obtain ⟨hW, hconc⟩ := o2M2_logConcentration ha hab hp hc hC hw hlo hhi
  have hd : 0 < p + 1 := by linarith
  have hb : 0 < b := ha.trans hab
  have hellb : 1 ≤ 1 + Real.log (1 / b) := by
    have h := Real.log_nonpos hb.le hb1
    simpa only [one_div, Real.log_inv] using (by linarith : 1 ≤ 1 + -Real.log b)
  have hw0 (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ w s :=
    (mul_nonneg hc.le (Real.rpow_nonneg (ha.trans_le hs.1).le p)).trans (hlo s hs)
  have hfS (s : ℝ) (hs : s ∈ Icc a b) : |f s| ≤ S := by
    apply (hfbound s hs).trans
    apply le_trans _ hcutoff
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hε)
    simp only [one_div, Real.log_inv]
    linarith [Real.log_le_log ha hs.1]
  have hellcont : ContinuousOn (fun s : ℝ => 1 + Real.log (1 / s)) (Icc a b) := by
    simp only [one_div, Real.log_inv]
    exact continuousOn_const.add
      (continuousOn_id.log (fun s hs => (ha.trans_le hs.1).ne')).neg
  have hiAbs : IntervalIntegrable (fun s => w s * |f s|) volume a b :=
    (hw.mul hf.abs).intervalIntegrable_of_Icc hab.le
  have hiEll : IntervalIntegrable (fun s => w s * (1 + Real.log (1 / s))) volume a b :=
    (hw.mul hellcont).intervalIntegrable_of_Icc hab.le
  have hmoment : (∫ s in a..b, w s * |f s|) ≤
      (A * ε) * (∫ s in a..b, w s * (1 + Real.log (1 / s))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le hiAbs (hiEll.const_mul _)
    intro s hs
    calc
      _ ≤ w s * (A * ε * (1 + Real.log (1 / s))) :=
        mul_le_mul_of_nonneg_left (hfbound s hs) (hw0 s hs)
      _ = _ := by ring
  have hmoment' : ((∫ s in a..b, w s * |f s|) / (∫ s in a..b, w s)) ≤
      A * ε * ((1 + C / c / (p + 1)) * (1 + Real.log (1 / b))) := by
    calc
      _ ≤ ((A * ε) * (∫ s in a..b, w s * (1 + Real.log (1 / s)))) /
          (∫ s in a..b, w s) := div_le_div_of_nonneg_right hmoment hW.le
      _ = (A * ε) * ((∫ s in a..b, w s * (1 + Real.log (1 / s))) /
          (∫ s in a..b, w s)) := by ring
      _ ≤ (A * ε) * (1 + Real.log (1 / b) + C / c / (p + 1)) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hε)
        have hD : 0 ≤ C / c / (p + 1) := by positivity
        nlinarith
  calc
    _ ≤ Real.exp (2 * S) * ((∫ s in a..b, w s * |f s|) / (∫ s in a..b, w s)) :=
      o2M2_weightedLogAverage hab.le hw hf hw0 hS hfS hW
    _ ≤ Real.exp (2 * S) *
        (A * ε * ((1 + C / c / (p + 1)) * (1 + Real.log (1 / b)))) := by gcongr
    _ = _ := by ring

end CriticalCollapse.O2Chain
