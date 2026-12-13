module

public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the complete first-scalar and radius comparisons give the weighted curve
trace and radius quotient bounds used when differentiating the weight. -/
theorem boundarySecond_first_factors {Y m K N q Ymax R rv pv C B : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hN : 1 ≤ N) (hYmax : Y ≤ Ymax) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hcurve : Y^(2*N) = K*m^(q+2)) (hRlo : m/4 ≤ R) (hRhi : R ≤ m)
    (hrv : |rv| ≤ C*(m^(q+2)+Y^(2*N-1)))
    (hpv : |pv| ≤ B*(Y^(N-1)*m^(-(1/2):ℝ)+m^(q+1))) :
    Real.sqrt R*|pv| ≤ B*(1+Ymax/Real.sqrt K)*Y^(N-1) ∧
      |rv|/(2*R) ≤ 2*C*(1+Real.sqrt K*Ymax^(N-1)) := by
  have hYm : 0 ≤ Ymax := hY.le.trans hYmax
  have hr : 0 < R := (by linarith : 0 < m/4).trans_le hRlo
  have hs := Real.sqrt_pos.mpr hm
  have hroot₁ : Real.sqrt m*m^(-(1/2):ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm]; norm_num
  have hroot₂ : Real.sqrt m*m^(q+1) = m^(q+3/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm]; congr 1; ring
  have Hfirst := mul_le_mul (Real.sqrt_le_sqrt hRhi) hpv (abs_nonneg _) (Real.sqrt_nonneg _)
  have he : Real.sqrt m*(B*(Y^(N-1)*m^(-(1/2):ℝ)+m^(q+1))) =
      B*(Y^(N-1)+m^(q+3/2)) := by
    calc
      _ = B*(Y^(N-1)*(Real.sqrt m*m^(-(1/2):ℝ))+Real.sqrt m*m^(q+1)) := by ring
      _ = _ := by rw [hroot₁,hroot₂,mul_one]
  rw [he] at Hfirst
  refine ⟨Hfirst.trans ?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (curve_higher_power_control hY hm hm1 hK hq hYmax hcurve) hB
    nlinarith only [H]
  · have hsmall := Real.rpow_le_one hm.le hm1 (by linarith : 0 ≤ q+1)
    have hp := (curve_sqrt_power_control hY hm hm1 hK hq hcurve).1
    have hpow : m^(q+2) = m*m^(q+1) := by
      conv_rhs => lhs; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm]; congr 1; ring
    have hyPow : Y^(2*N-1) = Y^(N-1)*Y^N := by rw [← Real.rpow_add hY]; congr 1; ring
    have HY := Real.rpow_le_rpow hY.le hYmax (by linarith : 0 ≤ N-1)
    have HC : Y^(N-1)*(Y^N*m^(-1:ℝ)) ≤ Ymax^(N-1)*Real.sqrt K :=
      mul_le_mul HY hp (by positivity) (by positivity)
    have Hnum : m^(q+2)+Y^(2*N-1) ≤ m*(1+Real.sqrt K*Ymax^(N-1)) := by
      rw [hpow,hyPow]
      rw [Real.rpow_neg_one] at HC
      have HC' := (mul_le_mul_of_nonneg_right HC hm.le)
      have hec : (Y^(N-1)*(Y^N*m⁻¹))*m = Y^(N-1)*Y^N := by field_simp
      rw [hec] at HC'
      nlinarith only [HC',mul_le_mul_of_nonneg_left hsmall hm.le]
    apply (div_le_div_of_nonneg_right (hrv.trans (mul_le_mul_of_nonneg_left Hnum hC)) (by positivity)).trans
    apply (div_le_iff₀ (by positivity : 0 < 2*R)).2
    have H := mul_le_mul_of_nonneg_left hRlo (show 0 ≤ 4*C*(1+Real.sqrt K*Ymax^(N-1)) by positivity)
    nlinarith only [H]

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the differentiated chart Jacobian and differentiated radius square root
preserve the required weighted boundary order. -/
theorem boundarySecond_weighted_assembly {Y N R rv pv pvv rawvv W T S D Ymax : ℝ}
    (hY : 0 < Y) (hN : 1 ≤ N) (hR : 0 < R) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hYmax : Y ≤ Ymax)
    (hfirst : Real.sqrt R*|pv| ≤ T*Y^(N-1))
    (hraw : Real.sqrt R*(2*N*Y^(2*N-1))^2*|rawvv| ≤ S*Y^(N-2))
    (hratio : |rv|/(2*R) ≤ D)
    (hchart : pvv = -(2*N-1)/Y*pv+(2*N*Y^(2*N-1))^2*rawvv)
    (hweight : W = rv/(2*Real.sqrt R)*pv+Real.sqrt R*pvv) :
    |W| ≤ ((2*N-1)*T+S+D*T*Ymax)*Y^(N-2) := by
  have hs := Real.sqrt_pos.mpr hR
  have hNN : 0 ≤ 2*N-1 := by linarith
  have hpow : Y^(N-1)/Y = Y^(N-2) := by
    calc
      Y^(N-1)/Y = Y^(N-1)/Y^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hY]; congr 1; ring
  have hVV : Real.sqrt R*|pvv| ≤ ((2*N-1)*T+S)*Y^(N-2) := by
    have H : |pvv| ≤ (2*N-1)/Y*|pv|+(2*N*Y^(2*N-1))^2*|rawvv| := by
      rw [hchart]
      have H := abs_add_le (-(2*N-1)/Y*pv) ((2*N*Y^(2*N-1))^2*rawvv)
      simp only [abs_mul,abs_div,abs_neg,abs_of_nonneg hNN,abs_of_pos hY,
        abs_of_nonneg (sq_nonneg (2*N*Y^(2*N-1)))] at H
      exact H
    have H' := mul_le_mul_of_nonneg_left H hs.le
    have Hf := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ (2*N-1)/Y by positivity)
    have he : (2*N-1)/Y*(T*Y^(N-1)) = (2*N-1)*T*Y^(N-2) := by
      rw [← hpow]; ring
    rw [he] at Hf
    nlinarith only [H',Hf,hraw]
  have he : |rv/(2*Real.sqrt R)*pv| = (|rv|/(2*R))*(Real.sqrt R*|pv|) := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos hs]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt hR.le]
    ring
  have hExtra := mul_le_mul hratio hfirst (by positivity : 0 ≤ Real.sqrt R*|pv|) hD
  have hpow' : Y^(N-1) = Y*Y^(N-2) := by
    conv_rhs => lhs; rw [← Real.rpow_one Y]
    rw [← Real.rpow_add hY]; congr 1; ring
  have hExtra' : |rv/(2*Real.sqrt R)*pv| ≤ D*T*Ymax*Y^(N-2) := by
    rw [he]
    apply hExtra.trans
    rw [hpow']
    have H := mul_le_mul_of_nonneg_left hYmax (show 0 ≤ D*T*Y^(N-2) by positivity)
    nlinarith only [H]
  rw [hweight]
  have H := abs_add_le (rv/(2*Real.sqrt R)*pv) (Real.sqrt R*pvv)
  rw [show |Real.sqrt R*pvv| = Real.sqrt R*|pvv| by rw [abs_mul,abs_of_pos hs]] at H
  nlinarith only [H,hExtra',hVV]

end CriticalCollapse.RiiOwnerB.AuditFix
