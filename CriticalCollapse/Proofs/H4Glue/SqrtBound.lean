module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph node H4-RII#exponent-bookkeeping, radius denominator
(H4MG-CLOSE L31, H4-CHECK L198–200): the source r>=U/4 converts every
inverse square root to the printed U^{-1/2} factor. -/
theorem h4Rii_invSqrt_bound {U r C : ℝ} (hU : 0 < U) (hC : 2 ≤ C)
    (hr : U/4 ≤ r) : |(Real.sqrt r)⁻¹| ≤ C*U^(-(1/2:ℝ)) := by
  have hr0 : 0 < r := (div_pos hU (by norm_num : (0:ℝ)<4)).trans_le hr
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_div hU.le] at hs
  norm_num at hs
  have hi : (Real.sqrt r)⁻¹ ≤ 2*(Real.sqrt U)⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div, mul_one_div]
    apply (div_le_div_iff₀ hsr hsU).2
    nlinarith only [hs]
  have he : U^(-(1/2:ℝ)) = (Real.sqrt U)⁻¹ := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hU.le]
  rw [abs_of_pos (inv_pos.mpr hsr),he]
  exact hi.trans (mul_le_mul_of_nonneg_right hC (inv_nonneg.mpr hsU.le))

end CriticalCollapse.H4Glue
