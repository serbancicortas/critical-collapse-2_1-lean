module

public import CriticalCollapse.Proofs.RiiEps.BootstrapCoefficients
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set BdBondi BondiConv2

/-- Graph node RIIE1-BD, first radial scalar difference (RIIE1-CLOSE
§6.2, (6.2)): the two chart derivatives give the relative-radius identity.
The scalar derivatives and radius denominators are paired at the same
source label and taken in each solution's own chart. -/
theorem first_strip_bondi_scalar_relative {eps rvE rv pvE pv : ℝ}
    (hr : 0 < rv) (hrE : 0 < rvE) :
    let m := Real.log (rvE/rv)
    pvE/rvE-(1-eps)*(pv/rv) =
      Real.exp (-m)*(pvE-(1-eps)*pv)/rv+
        (1-eps)*(pv/rv)*(Real.exp (-m)-1) := by
  intro m
  have he : Real.exp (-m) = rv/rvE := by
    dsimp only [m]
    rw [Real.exp_neg,Real.exp_log (div_pos hrE hr),inv_div]
  rw [he]
  field_simp [hr.ne',hrE.ne']
  <;> ring

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2, (6.2)): the two canonical
physical slices realize the paired first radial difference as the exact
chart expression, including the one-sided endpoints. -/
theorem first_strip_bondi_relative_on_slices {D DE : Set (ℝ × ℝ)}
    {r rE phi phiE : ℝ × ℝ → ℝ} {u a b aE bE v vE eps : ℝ}
    (hab : a < b) (habE : aE < bE)
    (hJ : fixedUSlice D u = Icc a b) (hJE : fixedUSlice DE u = Icc aE bE)
    (hr : ContDiffOn ℝ 3 r D) (hrE : ContDiffOn ℝ 3 rE DE)
    (hf : ContDiffOn ℝ 1 phi D) (hfE : ContDiffOn ℝ 1 phiE DE)
    (hpos : ∀ w ∈ Icc a b, 0 < partialV D r (u,w))
    (hposE : ∀ w ∈ Icc aE bE, 0 < partialV DE rE (u,w))
    (hv : v ∈ Icc a b) (hvE : vE ∈ Icc aE bE) :
    let J := (fun w => r (u,w)) '' Icc a b
    let JE := (fun w => rE (u,w)) '' Icc aE bE
    let rv := partialV D r (u,v)
    let rvE := partialV DE rE (u,vE)
    let pv := partialV D phi (u,v)
    let pvE := partialV DE phiE (u,vE)
    let m := Real.log (rvE/rv)
    derivWithin (radialSliceData rE phiE u aE bE) JE (rE (u,vE)) -
        (1-eps)*derivWithin (radialSliceData r phi u a b) J (r (u,v)) =
      Real.exp (-m)*(pvE-(1-eps)*pv)/rv+(1-eps)*(pv/rv)*(Real.exp (-m)-1) := by
  dsimp only
  rw [radialSliceData_first_radial hab hJ hr hf hpos v hv,
    radialSliceData_first_radial habE hJE hrE hfE hposE vE hvE]
  exact first_strip_bondi_scalar_relative (hpos v hv) (hposE vE hvE)

/-- Graph node RIIE1-BD, first radial scalar difference (RIIE1-CLOSE
§6.2): the source first-scalar row and the relative-radius estimate
control the physical radial scalar difference. The calculation keeps one
transverse power in the error for use in the lower and sharp Bondi
polynomials. -/
theorem first_strip_bondi_scalar_difference {U W a n eta C eps rvE rv pvE pv : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : a ≤ 1) (heta : 0 ≤ eta) (hna : 2+eta ≤ n) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hrE : 0 < rvE) (hr : U^(a+2)/C ≤ rv)
    (hlogSmall : |Real.log (rvE/rv)| ≤ (1/2:ℝ))
    (hlog : |Real.log (rvE/rv)| ≤ C*eps*U^(-eta))
    (hB : |pv/rv| ≤ C*(U^(-(1:ℝ))+W^(n-1)*U^(-a-5/2)))
    (hP : |pvE-(1-eps)*pv| ≤ C*eps*U^(-eta)*
      (U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))) :
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      4*C^2*eps*U^(-eta)*(U^(-(1:ℝ))+W^(n-1-eta)*U^(-a-5/2)) ∧
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      4*C^2*eps*U^(-eta)*(U^(-(1:ℝ))+W*U^(-(7/2):ℝ)) := by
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
  have hdelta : |Real.exp (-m)-1| ≤ 2*C*eps*U^(-eta) := by
    have hh := Real.abs_exp_sub_one_le (x := -m) (by rw [abs_neg]; exact hlogSmall.trans (by norm_num))
    rw [abs_neg] at hh
    exact hh.trans (by linarith only [hlog])
  have hx : Real.exp (-m) ≤ 2 := by
    have hh := Real.abs_exp_sub_one_le (x := -m) (by rw [abs_neg]; exact hlogSmall.trans (by norm_num))
    rw [abs_neg] at hh
    linarith only [le_abs_self (Real.exp (-m)-1), hh, hlogSmall]
  have hscale : (U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))*U^(-(a+2)) ≤ S := by
    dsimp only [S]
    rw [add_mul,mul_assoc, ← Real.rpow_add hU, ← Real.rpow_add hU,
      show a+1+(-(a+2)) = -(1:ℝ) by ring,
      show -(1/2:ℝ)+(-(a+2)) = -a-5/2 by ring]
  have h1 : |Real.exp (-m)*(pvE-(1-eps)*pv)/rv| ≤ 2*C^2*eps*U^(-eta)*S := by
    rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hr0,div_eq_mul_inv]
    calc
      _ ≤ (2*(C*eps*U^(-eta)*(U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))))*(C*U^(-(a+2))) := by
        gcongr
      _ = (2*C^2*eps*U^(-eta))*((U^(a+1)+W^(n-1-eta)*U^(-(1/2):ℝ))*U^(-(a+2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have h2 : |(1-eps)*(pv/rv)*(Real.exp (-m)-1)| ≤ 2*C^2*eps*U^(-eta)*S := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    calc
      _ ≤ 1*(C*S)*(2*C*eps*U^(-eta)) := by
        gcongr <;> linarith only [he0]
      _ = _ := by ring
  have hStrong : |pvE/rvE-(1-eps)*(pv/rv)| ≤ 4*C^2*eps*U^(-eta)*S := by
    rw [first_strip_bondi_scalar_relative hr0 hrE]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine ⟨hStrong,hStrong.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [S]
  exact add_le_add_right (mul_le_mul hWb (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith))
    (by positivity) hW) _

end CriticalCollapse.RiiEps
