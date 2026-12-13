module

public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiScalar

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (II-F-CLOSE §3.1 and RIIE1-CLOSE (6.2)):
the first radial scalar difference from the source uniform logarithmic
bound and its ε-weighted bound. The uniform log bound may be large,
as allowed by O2-BOOT with the RR-P1 cutoff. -/
theorem first_strip_bondi_scalar_difference_of_log_bound
    {U W a n eta C M eps rvE rv pvE pv : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : a ≤ 1) (heta : 0 ≤ eta) (hna : 2+eta ≤ n) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hrE : 0 < rvE) (hr : U^(a+2)/C ≤ rv)
    (hlogBound : |Real.log (rvE/rv)| ≤ M)
    (hlog : |Real.log (rvE/rv)| ≤ C*eps*U^(-eta))
    (hB : |pv/rv| ≤ C*(U^(-(1:ℝ))+W^(n-1)*U^(-a-5/2)))
    (hP : |pvE-(1-eps)*pv| ≤ C*eps*U^(-eta)*
      (U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))) :
    let E := Real.exp M+1
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      (2*E)*C^2*eps*U^(-eta)*(U^(-(1:ℝ))+W^(n-1-eta)*U^(-a-5/2)) ∧
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      (2*E)*C^2*eps*U^(-eta)*(U^(-(1:ℝ))+W*U^(-(7/2):ℝ)) := by
  intro E
  have hE : 2 ≤ E := by
    have hM : 0 ≤ M := (abs_nonneg _).trans hlogBound
    dsimp [E]
    linarith [Real.one_le_exp_iff.mpr hM]
  have hE0 : 0 ≤ E := by linarith
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hr0 : 0 < rv := (div_pos (Real.rpow_pos_of_pos hU _) hC0).trans_le hr
  let m := Real.log (rvE/rv)
  let S := U^(-(1:ℝ))+W^(n-1-eta)*U^(-a-5/2)
  have hWb : W^(n-1-eta) ≤ W := by
    rcases hW.eq_or_lt with hw | hw
    · rw [← hw, Real.zero_rpow (by linarith)]
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hW1
        (show 1 ≤ n-1-eta by linarith)
  have hWS : W^(n-1) ≤ W^(n-1-eta) := by
    rcases hW.eq_or_lt with hw | hw
    · rw [← hw,Real.zero_rpow (show n-1 ≠ 0 by linarith),
        Real.zero_rpow (show n-1-eta ≠ 0 by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge hw hW1 (by linarith)
  have hB' : |pv/rv| ≤ C*S := hB.trans (by dsimp only [S]; gcongr)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have huInv : rv⁻¹ ≤ C*U^(-(a+2)) := by
    have h := (inv_le_inv₀ hr0 (div_pos (Real.rpow_pos_of_pos hU _) hC0)).mpr hr
    rwa [inv_div,div_eq_mul_inv,← Real.rpow_neg hU.le] at h
  have hx0 : Real.exp (-m) ≤ Real.exp M := by
    apply Real.exp_le_exp.mpr
    exact (neg_le_abs m).trans hlogBound
  have hx : Real.exp (-m) ≤ E := hx0.trans (le_add_of_nonneg_right zero_le_one)
  have hdelta : |Real.exp (-m)-1| ≤ E*C*eps*U^(-eta) := by
    have habs : |Real.exp (-m)-1| ≤ E*|m| := by
      by_cases hm : |m| ≤ 1
      · have hh := Real.abs_exp_sub_one_le (x := -m) (by simpa only [abs_neg] using hm)
        rw [abs_neg] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right hE (abs_nonneg m))
      · have hh : |Real.exp (-m)-1| ≤ E := by
          calc
            _ ≤ |Real.exp (-m)|+|(1 : ℝ)| := abs_sub _ _
            _ = Real.exp (-m)+1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
            _ ≤ E := add_le_add_left hx0 _
        exact hh.trans (le_mul_of_one_le_right hE0 (le_of_not_ge hm))
    exact habs.trans ((mul_le_mul_of_nonneg_left hlog hE0).trans_eq (by ring))
  have hscale : (U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))*U^(-(a+2)) ≤ S := by
    dsimp only [S]
    rw [add_mul,mul_assoc, ← Real.rpow_add hU, ← Real.rpow_add hU,
      show a+1+(-(a+2)) = -(1:ℝ) by ring,
      show -(1/2:ℝ)+(-(a+2)) = -a-5/2 by ring]
  have h1 : |Real.exp (-m)*(pvE-(1-eps)*pv)/rv| ≤ E*C^2*eps*U^(-eta)*S := by
    rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hr0,div_eq_mul_inv]
    calc
      _ ≤ (E*(C*eps*U^(-eta)*(U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))))*(C*U^(-(a+2))) := by
        gcongr
      _ = (E*C^2*eps*U^(-eta))*((U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))*U^(-(a+2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have h2 : |(1-eps)*(pv/rv)*(Real.exp (-m)-1)| ≤ E*C^2*eps*U^(-eta)*S := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    calc
      _ ≤ 1*(C*S)*(E*C*eps*U^(-eta)) := by
        gcongr <;> linarith only [he0]
      _ = _ := by ring
  have hStrong : |pvE/rvE-(1-eps)*(pv/rv)| ≤ (2*E)*C^2*eps*U^(-eta)*S := by
    rw [first_strip_bondi_scalar_relative hr0 hrE]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine ⟨hStrong,hStrong.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [S]
  exact add_le_add_right (mul_le_mul hWb (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith))
    (by positivity) hW) _

end CriticalCollapse.RiiEps
