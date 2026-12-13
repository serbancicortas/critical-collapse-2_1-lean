module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData

/-- IIF-PHI raw matching weights (II-F-CLOSE section 4.5, (4.5.1)).
The actual matching coefficient and source cutoff bound X=|u/v|
and |v|^(c^2), with constants uniform before epsilon and the point. -/
theorem iifPhi_actual_matching_powers {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ E Kx Ky : ℝ, 0 < E ∧ E ≤ 1/16 ∧ 0 < Kx ∧ 0 < Ky ∧
      ∀ eps u : ℝ, 0 < eps → eps ≤ E → u ≤ Elem.uEps eps → |u| ≤ 1 →
        let v := vCurveEps (b0c n) Lambda eps u
        let a := b0c n^2
        |u/v| ≤ Kx*|u|^(-(a+1)) ∧ |v|^a ≤ Ky*|u|^(a*(a+2)) := by
  have hc := b0Par_c_sq n hn
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith only [hnR]
  have hc0 := (b0Par_c_pos n hn).ne'
  obtain ⟨E,hE,hE16,HK⟩ := epsilon_curve_coefficient_half hc0 hLambda
  obtain ⟨Z,hZ,HZ⟩ := firstStrip_uniform_source_width hn hc hLambda
  let K := ((4:ℝ)^zC (b0c n)*|Lambda|^(1/b0c n^2))/2
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)) (by norm_num)
  refine ⟨E,K⁻¹,Z^((2*(n:ℝ))-1),hE,hE16,inv_pos.mpr hK,
    Real.rpow_pos_of_pos hZ _,?_⟩
  intro eps u he heE hu hu1 v a
  have he16 := heE.trans hE16
  have hu0 := hu.trans_lt (Elem.uEps_neg he)
  have hU := abs_pos.mpr hu0.ne
  have hce : cEps (b0c n) eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hv0 : v < 0 := vCurveEps_neg _ _ _ _ hLambda hce hu0
  have hv := abs_pos.mpr hv0.ne
  have hceLe : (cEps (b0c n) eps)^2 ≤ a := by
    have hsq : (1-eps)^2 ≤ 1 := by nlinarith only [he,he16]
    dsimp [cEps,a]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (b0c n))]
  have hV : K*|u|^(a+2) ≤ |v| := by
    have hLower := (HK eps he.le heE).le
    have hKe : 0 < curveCoeffEps (b0c n) Lambda eps := hK.trans_le hLower
    have hPower := Real.rpow_le_rpow_of_exponent_ge hU hu1
      (show (cEps (b0c n) eps)^2+2 ≤ a+2 by linarith only [hceLe])
    dsimp only [v]
    rw [epsilon_curve_monomial hce,abs_neg,abs_of_nonneg
      (mul_nonneg hKe.le (Real.rpow_nonneg (abs_nonneg u) _))]
    exact mul_le_mul hLower hPower (by positivity) (hK.le.trans hLower)
  have hRatio : |u/v| ≤ K⁻¹*|u|^(-(a+1)) := by
    rw [abs_div]
    apply (div_le_iff₀ hv).2
    calc
      _ = (K⁻¹*|u|^(-(a+1)))*(K*|u|^(a+2)) := by
        rw [show (K⁻¹*|u|^(-(a+1)))*(K*|u|^(a+2)) =
          (K⁻¹*K)*(|u|^(-(a+1))*|u|^(a+2)) by ring,
          inv_mul_cancel₀ hK.ne',one_mul,← Real.rpow_add hU,
          show -(a+1)+(a+2) = 1 by ring,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hWidth := HZ eps u v he he16 hu hv0 le_rfl
  have hbeta : a*(a+2) = ((a+2)/(2*(n:ℝ)))*(2*(n:ℝ)-1) := by
    dsimp only [a]
    rw [hc]
    field_simp
  have hPower := strip_monomial_bound hU hu1 hZ.le
    (by simpa only [abs_abs] using hWidth)
    (show (0:ℝ) ≤ 2*(n:ℝ)-1 by linarith only [hnR])
    (show a*(a+2) ≤ 0+((a+2)/(2*(n:ℝ)))*(2*(n:ℝ)-1) by rw [hbeta]; linarith)
  simp only [Real.rpow_zero,one_mul,abs_abs] at hPower
  have hweight : |B0.b0Vchart n v|^(2*(n:ℝ)-1) = |v|^a := by
    change |-(|v|^(1/(2*(n:ℝ))))|^(2*(n:ℝ)-1) = _
    rw [abs_neg,abs_of_nonneg (by positivity),← Real.rpow_mul hv.le]
    congr 1
    dsimp only [a]
    rw [hc]
    field_simp
  exact ⟨hRatio,by rwa [hweight] at hPower⟩

end CriticalCollapse.MiscBGB
