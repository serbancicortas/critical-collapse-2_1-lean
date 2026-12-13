module

public import CriticalCollapse.Proofs.MiscBGB.SharpScalar

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-SLOPE-E/S2-K20 denominator step (BDFAM-CLOSE sections 2.2,
2.6): G0 yields the inverse radial Jacobian and gamma powers directly. -/
theorem geometry_denominator_bounds {U s a A rv gamma : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hs : 0 ≤ s) (hA : 1 ≤ A) (ha : a ≤ 1)
    (hrv : A⁻¹ * (U ^ (a + 2) + s) ≤ rv)
    (hgamma0 : 0 ≤ gamma)
    (hgamma : gamma ≤ A * (U ^ a / (U ^ (a + 2) + s))) :
    0 < rv ∧ |rv⁻¹| ≤ A * U ^ (-3 : ℝ) ∧ |gamma| ≤ A * U ^ (-2 : ℝ) := by
  have hA0 : 0 < A := by linarith
  have hsum : 0 < U ^ (a + 2) + s := by positivity
  have hrv0 : 0 < rv := (mul_pos (inv_pos.mpr hA0) hsum).trans_le hrv
  have hlow : A⁻¹ * U ^ (3 : ℝ) ≤ rv := by
    calc
      _ ≤ A⁻¹ * U ^ (a + 2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
      _ ≤ _ := (by nlinarith [inv_pos.mpr hA0] : A⁻¹ * U ^ (a + 2) ≤ A⁻¹ * (U ^ (a + 2) + s)).trans hrv
  have hiv : |rv⁻¹| ≤ A * U ^ (-3 : ℝ) := by
    rw [abs_of_pos (inv_pos.mpr hrv0)]
    apply (inv_le_iff_one_le_mul₀ hrv0).2
    have he : (A⁻¹ * U ^ (3 : ℝ)) * (A * U ^ (-3 : ℝ)) = 1 := by
      calc
        _ = (A⁻¹ * A) * (U ^ (3 : ℝ) * U ^ (-3 : ℝ)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hA0.ne', ← Real.rpow_add hU]; norm_num
    have hh := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ A * U ^ (-3 : ℝ))
    rw [he] at hh
    nlinarith only [hh]
  refine ⟨hrv0, hiv, ?_⟩
  rw [abs_of_nonneg hgamma0]
  apply hgamma.trans
  apply mul_le_mul_of_nonneg_left _ hA0.le
  calc
    _ ≤ U ^ a / U ^ (a + 2) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by linarith)
    _ = U ^ (-2 : ℝ) := by rw [← Real.rpow_sub hU]; congr 1 <;> ring

end CriticalCollapse.MiscBGB
