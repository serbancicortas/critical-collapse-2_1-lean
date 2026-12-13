module

public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the exact actual matching curve controls the higher incoming-radius power
in the Region I second-scalar error, with a coefficient fixed before the point. -/
theorem curve_higher_power_control {Y m K N q Ymax : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hYmax : Y ≤ Ymax) (hcurve : Y^(2*N) = K*m^(q+2)) :
    m^(q+3/2) ≤ (Ymax/Real.sqrt K)*Y^(N-1) := by
  have he : Y^N = Real.sqrt K*m^((q+2)/2) := by
    calc
      Y^N = Real.sqrt (Y^(2*N)) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul hY.le]; congr 1; ring
      _ = Real.sqrt (K*m^(q+2)) := congrArg Real.sqrt hcurve
      _ = _ := by rw [Real.sqrt_mul hK.le]; simp only [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul hm.le]; congr 2; ring
  have hsmall := Real.rpow_le_rpow_of_exponent_ge hm hm1
    (by linarith : (q+2)/2 ≤ q+3/2)
  have H : m^(q+3/2) ≤ Y^N/Real.sqrt K := by
    rw [he,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hK).ne']
    exact hsmall
  apply H.trans
  have hpow : Y^N = Y*Y^(N-1) := by
    conv_rhs => lhs; rw [← Real.rpow_one Y]
    rw [← Real.rpow_add hY]; congr 1; ring
  rw [hpow]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hYmax (by positivity))
    (Real.sqrt_nonneg K)).trans_eq (by ring)

end CriticalCollapse.RiiOwnerB
