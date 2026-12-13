module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Rii283

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): exact negative-power integral on a negative outgoing slice. -/
lemma negative_power_integral {q a b : ℝ} (hq : q < 1) (hab : a ≤ b) (hb : b < 0) :
    (∫ v in a..b, |v| ^ (-q)) = (|a| ^ (1 - q) - |b| ^ (1 - q)) / (1 - q) := by
  have he : (∫ v in a..b, |v| ^ (-q)) = ∫ v in a..b, (-v) ^ (-q) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hab] at hv
    change |v| ^ (-q) = (-v) ^ (-q)
    rw [abs_of_neg (hv.2.trans_lt hb)]
  rw [he, intervalIntegral.integral_comp_neg (f := fun v : ℝ => v ^ (-q)),
    integral_rpow (Or.inl (by linarith : -1 < -q)),
    abs_of_neg (hab.trans_lt hb), abs_of_neg hb]
  simp only [show -q + 1 = 1 - q by ring]

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608–1615): the power kernel is integrable up to every negative outgoing
endpoint and bounded independently of that endpoint. -/
lemma negative_power_integral_le {q a b : ℝ} (hq : q < 1) (hab : a ≤ b) (hb : b < 0) :
    (∫ v in a..b, |v| ^ (-q)) ≤ |a| ^ (1 - q) / (1 - q) := by
  rw [negative_power_integral hq hab hb]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (abs_nonneg b) _)) (by linarith)

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608): integration of the outgoing derivative comparison on its actual
closed source interval, using within-interval derivatives throughout. -/
lemma radius_slice_integral_bound {q a b X H : ℝ} {f f' : ℝ → ℝ}
    (hq : q < 1) (hab : a ≤ b) (hb : b < 0) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ v ∈ Icc a b, HasDerivWithinAt f (f' v) (Icc a b) v)
    (hbound : ∀ v ∈ Icc a b, |f' v| ≤ H * (1 + X ^ (q + 2) * |v| ^ (-q))) :
    |f b - f a| ≤ H * ((b - a) + X ^ (q + 2) * (|a| ^ (1 - q) / (1 - q))) := by
  have hi := hf'.intervalIntegrable_of_Icc (μ := volume) hab
  have hEq : (∫ v in a..b, f' v) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun v hv => (hd v ⟨hv.1.le, hv.2.le⟩).hasDerivAt (Icc_mem_nhds hv.1 hv.2)) hi
  have hk : ContinuousOn (fun v : ℝ => |v| ^ (-q)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (abs_ne_zero.mpr (hv.2.trans_lt hb).ne))
  have hg : ContinuousOn (fun v : ℝ => H * (1 + X ^ (q + 2) * |v| ^ (-q))) (Icc a b) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hk))
  have hmono := intervalIntegral.integral_mono_on hab hi.abs (hg.intervalIntegrable_of_Icc hab) hbound
  have hformula : (∫ v in a..b, H * (1 + X ^ (q + 2) * |v| ^ (-q))) =
      H * ((b - a) + X ^ (q + 2) * (∫ v in a..b, |v| ^ (-q))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const ((hk.intervalIntegrable_of_Icc hab).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, mul_one]
  rw [hformula] at hmono
  calc
    _ = |∫ v in a..b, f' v| := by rw [hEq]
    _ ≤ ∫ v in a..b, |f' v| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ H * ((b - a) + X ^ (q + 2) * (∫ v in a..b, |v| ^ (-q))) := hmono
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hH
      have hh := mul_le_mul_of_nonneg_left (negative_power_integral_le hq hab hb)
        (Real.rpow_nonneg hX (q + 2))
      linarith only [hh]

end CriticalCollapse.Rii283
