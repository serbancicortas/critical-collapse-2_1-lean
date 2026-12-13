module

public import CriticalCollapse.Proofs.RrChainD.ScalarSecondWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): a positive-endpoint
power integral preserves a prescribed width/time monomial. The factor
four is uniform whenever the time antiderivative exponent is at least
one quarter. -/
theorem strip2_weightedPowerIntegralUpper {u v W p b d e : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hp : (1 : ℝ)/4 ≤ p+1) (hd : 0 ≤ d) (hdb : d ≤ b) (he : e ≤ p+1) :
    W^b*(∫ s in u..v, |s|^p) ≤ 4*(W^d*|u|^e) := by
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have H := strip2_powerIntegralUpper huv hv (by linarith : -1 < p)
  have HI : (∫ s in u..v, |s|^p) ≤ 4*|u|^e := by
    calc
      _ ≤ |u|^(p+1)/(p+1) := H
      _ ≤ 4*|u|^(p+1) := (div_le_iff₀ (by linarith : 0 < p+1)).mpr (by
        nlinarith only [mul_nonneg (Real.rpow_nonneg hU.le (p+1)) (show 0 ≤ 4*(p+1)-1 by linarith)])
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 he) (by norm_num)
  have HW := Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd hdb
  have HH := mul_le_mul HW HI (intervalIntegral.integral_nonneg huv (fun s _ => by positivity))
    (Real.rpow_nonneg hW d)
  nlinarith only [HH]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): all negative-time
third-scalar source integrals with loss at most five halves are bounded
by the same width power and one coefficient before the cone scales. -/
theorem strip2_weightedPowerIntegralLower {u v W p b d q K : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hp : p ≤ -(5 : ℝ)/4) (hloss : -p-1 ≤ (5 : ℝ)/2)
    (hb : d+2*q*(-p-1) ≤ b)
    (hwidth : W^q ≤ K*|v|^((1 : ℝ)/2)) :
    W^b*(∫ s in u..v, |s|^p) ≤ 4*K^5*W^d := by
  have hT : 0 < |v| := abs_pos.mpr hv.ne
  have hK0 : 0 ≤ K := by linarith
  have H := strip2_powerIntegralLowerScale huv hv (by linarith : p < -1)
  have HI : (∫ s in u..v, |s|^p) ≤ 4*|v|^(-(-p-1)) := by
    calc
      _ ≤ |v|^(p+1)/(-(p+1)) := H
      _ ≤ 4*|v|^(p+1) := (div_le_iff₀ (by linarith : 0 < -(p+1))).mpr (by
        nlinarith only [mul_nonneg (Real.rpow_nonneg hT.le (p+1))
          (show 0 ≤ 4*(-(p+1))-1 by linarith)])
      _ = _ := by congr 2; ring
  have HW := strip2_widthPowerLoss hT hW hK0 hq (by linarith : 0 ≤ -p-1)
    (b := b) (by linarith) hwidth
  have HB := Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd
    (show d ≤ b-2*q*(-p-1) by linarith)
  have HK : K^(2*(-p-1)) ≤ K^5 := by
    rw [← Real.rpow_natCast K 5]
    change K^(2*(-p-1)) ≤ K^(5 : ℝ)
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  calc
    _ ≤ W^b*(4*|v|^(-(-p-1))) := mul_le_mul_of_nonneg_left HI (Real.rpow_nonneg hW _)
    _ = 4*(W^b*|v|^(-(-p-1))) := by ring
    _ ≤ 4*(K^(2*(-p-1))*W^(b-2*q*(-p-1))) := by gcongr
    _ ≤ 4*(K^5*W^d) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RrChainD
