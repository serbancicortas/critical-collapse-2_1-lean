module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5, gamma-tail repair): the actual
pointwise scalar estimate and the outgoing radius lower bound control the
log-gamma derivative after multiplication by |u| cubed. This weight remains
positive at every point of C0-minus and may vanish only at the excluded vertex. -/
theorem gamma_tail_weight_bound {X q r rv pv C S : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hq : q ≤ 1) (hr : 0 ≤ r) (hrX : r ≤ X)
    (hC : 0 < C)
    (hrv : C⁻¹ * X ^ (q + 2) ≤ rv)
    (hpv : |pv| ≤ S * X ^ (-(1 / 2) : ℝ)) :
    |X ^ (3 : ℕ) * (r * pv ^ 2 / rv)| ≤ C * S ^ 2 := by
  have hrvpos : 0 < rv := (by positivity : 0 < C⁻¹ * X ^ (q + 2)).trans_le hrv
  have hpow : X ^ (3 : ℕ) ≤ X ^ (q + 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hX hX1
    norm_num
    linarith
  have hroot : (X ^ (-(1 / 2) : ℝ)) ^ (2 : ℕ) = X⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    norm_num [Real.rpow_neg_one]
  have hpvsq : pv ^ 2 ≤ S ^ 2 / X := by
    have H := mul_self_le_mul_self (abs_nonneg pv) hpv
    have he : (S * X ^ (-(1 / 2) : ℝ)) * (S * X ^ (-(1 / 2) : ℝ)) = S ^ 2 / X := by
      rw [← pow_two, mul_pow, hroot, div_eq_mul_inv]
    rw [he] at H
    nlinarith only [H, sq_abs pv]
  have hnum : r * pv ^ 2 ≤ S ^ 2 := by
    have H := mul_le_mul hrX hpvsq (sq_nonneg pv) hX.le
    simpa only [mul_div_cancel₀ _ hX.ne'] using H
  have hscale : X ^ (3 : ℕ) ≤ C * rv := by
    have H := mul_le_mul_of_nonneg_left hrv hC.le
    have he : C * (C⁻¹ * X ^ (q + 2)) = X ^ (q + 2) := by field_simp
    rw [he] at H
    exact hpow.trans H
  rw [abs_of_nonneg (by positivity : 0 ≤ X ^ (3 : ℕ) * (r * pv ^ 2 / rv)),
    ← mul_div_assoc, div_le_iff₀ hrvpos]
  calc
    X ^ (3 : ℕ) * (r * pv ^ 2) ≤ X ^ (3 : ℕ) * S ^ 2 :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ (C * rv) * S ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg S)
    _ = _ := by ring

end CriticalCollapse.RiiOwnerB
