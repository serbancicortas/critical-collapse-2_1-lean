module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8): the exact A4
source is bounded using Z0 and the logarithmic A3 error. The estimate
is linear in that error, so an improved A3 bound can be inserted before
choosing the common bootstrap constant. -/
theorem strip2B_radiusLogSourceBound {U r gamma gammaA C a : ℝ}
    (hU : 0 < U) (hg : 0 < gamma) (hga : 0 < gammaA) (hC : 0 ≤ C)
    (hlog : |Real.log (gamma/gammaA)| ≤ 1/2)
    (hGa : gammaA ≤ C*U^(-2 : ℝ))
    (hr : |r-U/2| ≤ C*U^(a+2)) :
    |gamma*r-gammaA*U/2| ≤
      2*C^2*U^a+C*U^(-1 : ℝ)*|Real.log (gamma/gammaA)| := by
  let e := Real.log (gamma/gammaA)
  have hdiff : |gamma-gammaA| ≤ 2*gammaA*|e| := by
    have hh := Real.abs_exp_sub_one_le (hlog.trans (by norm_num : (1/2 : ℝ) ≤ 1))
    rw [Real.exp_log (div_pos hg hga)] at hh
    have he : gamma-gammaA = gammaA*(gamma/gammaA-1) := by field_simp
    rw [he,abs_mul,abs_of_pos hga]
    nlinarith only [mul_le_mul_of_nonneg_left hh hga.le]
  have hgupper : gamma ≤ 2*gammaA := by
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*gammaA by positivity)
    have habs := le_abs_self (gamma-gammaA)
    dsimp [e] at hdiff
    nlinarith only [hdiff,hh,habs]
  have hgaU : gamma ≤ 2*C*U^(-2 : ℝ) := by linarith only [hgupper,hGa]
  have hfirst : gamma*|r-U/2| ≤ 2*C^2*U^a := by
    have hh := mul_le_mul hgaU hr (abs_nonneg _) (by positivity : 0 ≤ 2*C*U^(-2 : ℝ))
    calc
      _ ≤ (2*C*U^(-2 : ℝ))*(C*U^(a+2)) := hh
      _ = 2*C^2*(U^(-2 : ℝ)*U^(a+2)) := by ring
      _ = _ := by rw [← Real.rpow_add hU,show (-2 : ℝ)+(a+2) = a by ring]
  have hsecond : U/2*|gamma-gammaA| ≤ C*U^(-1 : ℝ)*|e| := by
    have hh := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ U/2 by positivity)
    have hh' := mul_le_mul_of_nonneg_right hGa (show 0 ≤ U*|e| by positivity)
    have he : U*U^(-2 : ℝ) = U^(-1 : ℝ) := by
      calc
        _ = U^(1 : ℝ)*U^(-2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hU]; norm_num
    calc
      _ ≤ U*gammaA*|e| := by nlinarith only [hh]
      _ ≤ U*(C*U^(-2 : ℝ))*|e| := by nlinarith only [hh']
      _ = C*(U*U^(-2 : ℝ))*|e| := by ring
      _ = _ := by rw [he]
  calc
    _ = |gamma*(r-U/2)+(U/2)*(gamma-gammaA)| := by congr 1; ring
    _ ≤ |gamma*(r-U/2)|+|(U/2)*(gamma-gammaA)| := abs_add_le _ _
    _ = gamma*|r-U/2|+(U/2)*|gamma-gammaA| := by
      rw [abs_mul,abs_mul,abs_of_pos hg,abs_of_nonneg (show 0 ≤ U/2 by positivity)]
    _ ≤ _ := add_le_add hfirst hsecond

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.8): every positive
incoming power has a uniform integral bound independent of the
terminal cone scale. This is used after the improved A3 estimate. -/
theorem strip2B_incomingPowerIntegral {T U p : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : 0 < p) :
    (∫ s in -U..-T, |s|^(p-1)) ≤ U^p/p := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have heq : (∫ s in -U..-T, |s|^(p-1)) = ∫ s in T..U, s^(p-1) := by
    calc
      _ = ∫ s in -U..-T, (-s)^(p-1) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hab] at hs
        change |s|^(p-1) = (-s)^(p-1)
        rw [abs_of_neg (hs.2.trans_lt (neg_neg_of_pos hT))]
      _ = _ := by
        simpa only [neg_neg] using
          (intervalIntegral.integral_comp_neg (a := -U) (b := -T) (fun s : ℝ => s^(p-1)))
  rw [heq,integral_rpow (Or.inl (by linarith : -1 < p-1))]
  have he : p-1+1 = p := by ring
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hT.le p)) hp.le

end CriticalCollapse.RrChainC
