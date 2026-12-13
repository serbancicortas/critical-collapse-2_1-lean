module

public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory

/-- Graph node R63B-5(a): the source
small logarithmic radius bound gives the sharp absolute derivative interval. -/
theorem r63b5_dvInterval {d : ℝ} (hd : 0 < d)
    (hlog : |Real.log (2 * d)| ≤ Real.log (3 / 2)) :
    (1 / 3 : ℝ) ≤ d ∧ d ≤ 3 / 4 := by
  have hlo := Real.exp_le_exp.mpr (abs_le.mp hlog).1
  have hhi := Real.exp_le_exp.mpr (abs_le.mp hlog).2
  rw [Real.exp_log (mul_pos (by norm_num) hd), Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hhi
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.exp_log (mul_pos (by norm_num) hd)] at hlo
  norm_num at hlo hhi
  constructor <;> linarith

/-- Graph node R63B-5(d): the same logarithmic
bound converts to the source improved derivative estimate with coefficient 3/4. -/
theorem r63b5_dvError {d : ℝ} (hd : 0 < d)
    (hlog : |Real.log (2 * d)| ≤ Real.log (3 / 2)) :
    |d - 1 / 2| ≤ (3 / 4 : ℝ) * |Real.log (2 * d)| := by
  have hh := rrP_exp_sub_one hlog
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.exp_log (mul_pos (by norm_num) hd)] at hh
  have he : |2 * d - 1| = 2 * |d - 1 / 2| := by
    rw [show 2 * d - 1 = 2 * (d - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [he] at hh
  linarith

/-- Graph node R63B-5(b): the source incoming
radius error gives both absolute derivative bounds. -/
theorem r63b5_duInterval {d : ℝ} (hd : |d + 1 / 2| ≤ (1 / 4 : ℝ)) :
    (1 / 4 : ℝ) ≤ -d ∧ -d ≤ 3 / 4 := by
  have hh := abs_le.mp hd
  constructor <;> linarith

/-- Graph node R63B-5(c): the two actual radius
comparisons give the sharper ratio [4/9,9/4], hence the stated [1/3,3]. -/
theorem r63b5_radiusRatio {l rE r : ℝ} (hl : 0 < l)
    (he0 : l / 3 ≤ rE) (he1 : rE ≤ 3 * l / 4)
    (hr0 : l / 3 ≤ r) (hr1 : r ≤ 3 * l / 4) :
    (4 / 9 : ℝ) ≤ rE / r ∧ rE / r ≤ 9 / 4 ∧
    (1 / 3 : ℝ) ≤ rE / r ∧ rE / r ≤ 3 := by
  have hr : 0 < r := by linarith
  have hlo : (4 / 9 : ℝ) ≤ rE / r := by
    rw [le_div_iff₀ hr]
    linarith
  have hhi : rE / r ≤ (9 / 4 : ℝ) := by
    rw [div_le_iff₀ hr]
    linarith
  exact ⟨hlo, hhi, by linarith, by linarith⟩

/-- Graph node R63B-5(d): the epsilon
weight is bounded by the background weight since X is at least one. -/
theorem r63b5_weightMonotone {X c eps : ℝ} (hX : 1 ≤ X)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    X ^ ((NCData.cEps c eps) ^ 2) ≤ X ^ (c ^ 2) := by
  apply Real.rpow_le_rpow_of_exponent_le hX
  unfold NCData.cEps
  rw [mul_pow]
  have hs : (1 - eps) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg c]

end CriticalCollapse.Rrx294
