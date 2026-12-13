module

public import CriticalCollapse.Proofs.RrChainD.SecondLapseWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, G3): the mixed
radius term fits the complete square-root scalar weight. The elementary
square inequality handles the transition between the two scales. -/
theorem strip2G_scalarSecondMixedWeight {U W a m : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    W^(m-1-m/(a+2))*U^(a+(3 : ℝ)/2) ≤
      U^(2*a+(5 : ℝ)/2)+W^(m-2) := by
  have hq : m/(a+2) ≤ m/2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hx : (W^(m-1-m/(a+2)))^2 ≤ W^(m-2) := by
    rw [← Real.rpow_mul_natCast hW]
    exact Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith) (by linarith)
  have hy : (U^(a+(3 : ℝ)/2))^2 ≤ U^(2*a+(5 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast hU.le]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hs := sq_nonneg (W^(m-1-m/(a+2))-U^(a+(3 : ℝ)/2))
  have hn : 0 ≤ U^(2*a+(5 : ℝ)/2)+W^(m-2) := by positivity
  nlinarith only [hx,hy,hs,hn]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, G3): exact full
expansion of the differentiated scalar source majorant into seven power
monomials, valid at the zero outgoing edge as well. -/
theorem strip2G_scalarSecondPolynomial {U W a m : ℝ}
    (hU : 0 < U) (hW : 0 ≤ W) (hm : 4 ≤ m) :
    (U^(2*a+3)+U^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2))*U^(-(3 : ℝ)/2)+
      (U^(a+2)+W^(2*m-1))*U^(-(3 : ℝ)/2)*(U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2))+
      (U^(a+2)+W^(2*m-1))^2*U^(-(5 : ℝ)/2) =
      3*U^(2*a+(3 : ℝ)/2)+W^(m-1-m/(a+2))*U^(a+(1 : ℝ)/2)+
      W^(2*m-2)*U^(-(3 : ℝ)/2)+W^(m-1)*U^a+
      3*W^(2*m-1)*U^(a-(1 : ℝ)/2)+W^(3*m-2)*U^(-2 : ℝ)+
      W^(4*m-2)*U^(-(5 : ℝ)/2) := by
  have t1 : U^(2*a+3)*U^(-(3 : ℝ)/2) = U^(2*a+(3 : ℝ)/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have t2 : U^(a+2)*U^(-(3 : ℝ)/2) = U^(a+(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have t3 : U^(a+2)*U^(-(3 : ℝ)/2)*U^(a+1) = U^(2*a+(3 : ℝ)/2) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]; congr 1; ring
  have t4 : U^(a+2)*U^(-(3 : ℝ)/2)*U^(-(1 : ℝ)/2) = U^a := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]; congr 1; ring
  have t5 : U^(-(3 : ℝ)/2)*U^(a+1) = U^(a-(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have t6 : U^(-(3 : ℝ)/2)*U^(-(1 : ℝ)/2) = U^(-2 : ℝ) := by
    rw [← Real.rpow_add hU]; norm_num
  have t7 : (U^(a+2))^2*U^(-(5 : ℝ)/2) = U^(2*a+(3 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast hU.le, ← Real.rpow_add hU]; congr 1; ring
  have t8 : U^(a+2)*U^(-(5 : ℝ)/2) = U^(a-(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have w1 : W^(2*m-1)*W^(m-1) = W^(3*m-2) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) (by linarith)]; congr 1; ring
  have w2 : (W^(2*m-1))^2 = W^(4*m-2) := by
    rw [← Real.rpow_mul_natCast hW]; congr 1; ring
  calc
    _ = U^(2*a+3)*U^(-(3 : ℝ)/2)+W^(m-1-m/(a+2))*(U^(a+2)*U^(-(3 : ℝ)/2))+
        W^(2*m-2)*U^(-(3 : ℝ)/2)+U^(a+2)*U^(-(3 : ℝ)/2)*U^(a+1)+
        W^(m-1)*(U^(a+2)*U^(-(3 : ℝ)/2)*U^(-(1 : ℝ)/2))+
        W^(2*m-1)*(U^(-(3 : ℝ)/2)*U^(a+1))+(W^(2*m-1)*W^(m-1))*(U^(-(3 : ℝ)/2)*U^(-(1 : ℝ)/2))+
        (U^(a+2))^2*U^(-(5 : ℝ)/2)+2*W^(2*m-1)*(U^(a+2)*U^(-(5 : ℝ)/2))+
        (W^(2*m-1))^2*U^(-(5 : ℝ)/2) := by ring
    _ = _ := by rw [t1,t3,t4,t2,t5,t6,t7,t8,w1,w2]; ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, G3): every term
in the full differentiated scalar source integrates with one coefficient
before both cone scales; the negative time powers retain and then absorb
their outgoing endpoint losses. -/
theorem strip2G_scalarSecondPolynomialIntegral {u v W a m K : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hK : 1 ≤ K)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*|v|^((1 : ℝ)/2)) :
    (∫ s in u..v,
      3*|s|^(2*a+(3 : ℝ)/2)+W^(m-1-m/(a+2))*|s|^(a+(1 : ℝ)/2)+
      W^(2*m-2)*|s|^(-(3 : ℝ)/2)+W^(m-1)*|s|^a+
      3*W^(2*m-1)*|s|^(a-(1 : ℝ)/2)+W^(3*m-2)*|s|^(-2 : ℝ)+
      W^(4*m-2)*|s|^(-(5 : ℝ)/2)) ≤
      12*K^3*(|u|^(2*a+(5 : ℝ)/2)+W^(m-2)) := by
  let q := m/(a+2)
  let d := m-2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hT : 0 < |v| := abs_pos.mpr hv.ne
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have hK0 : 0 ≤ K := by linarith
  have wle (e : ℝ) (he : d ≤ e) : W^e ≤ W^d :=
    Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd he
  have hunit (p : ℝ) (hp : 0 ≤ p) : (∫ s in u..v, |s|^p) ≤ |u|^(p+1) :=
    (strip2_powerIntegralUpper huv hv (by linarith)).trans
      (div_le_self (by positivity) (by linarith))
  have H1 : 3*(∫ s in u..v, |s|^(2*a+(3 : ℝ)/2)) ≤ 3*|u|^(2*a+(5 : ℝ)/2) := by
    have H := hunit (2*a+(3 : ℝ)/2) (by linarith)
    have he : 2*a+(3 : ℝ)/2+1 = 2*a+(5 : ℝ)/2 := by ring
    rw [he] at H
    linarith only [H]
  have H2 : W^(m-1-q)*(∫ s in u..v, |s|^(a+(1 : ℝ)/2)) ≤
      |u|^(2*a+(5 : ℝ)/2)+W^d := by
    have H := mul_le_mul_of_nonneg_left (hunit (a+(1 : ℝ)/2) (by linarith))
      (Real.rpow_nonneg hW (m-1-q))
    have he : a+(1 : ℝ)/2+1 = a+(3 : ℝ)/2 := by ring
    rw [he] at H
    exact H.trans (strip2G_scalarSecondMixedWeight hU hU1 hW hW1 ha hm)
  have H3 : W^(2*m-2)*(∫ s in u..v, |s|^(-(3 : ℝ)/2)) ≤ 2*K*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show -(3 : ℝ)/2 < -1 by norm_num)
    norm_num only [show -(3 : ℝ)/2+1 = -(1 : ℝ)/2 by norm_num,neg_neg] at H
    have HM := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hW (2*m-2))
    have HW := strip2_widthHalfLoss hT hW hq (b := 2*m-2) (by linarith) hwidth
    have HC := mul_le_mul_of_nonneg_left (wle (2*m-2-q) (by dsimp [d]; linarith)) hK0
    nlinarith only [HM,HW,HC]
  have H4 : W^(m-1)*(∫ s in u..v, |s|^a) ≤ W^d := by
    have H := (hunit a (by linarith)).trans (Real.rpow_le_one hU.le hU1 (by linarith))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hW _) H).trans (wle _ (by dsimp [d]; linarith))
  have H5 : 3*W^(2*m-1)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2)) ≤ 3*W^d := by
    have H := (hunit (a-(1 : ℝ)/2) (by linarith)).trans (Real.rpow_le_one hU.le hU1 (by linarith))
    have HH := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 3*W^(2*m-1))
    have HW := wle (2*m-1) (by dsimp [d]; linarith)
    nlinarith only [HH,HW]
  have H6 : W^(3*m-2)*(∫ s in u..v, |s|^(-2 : ℝ)) ≤ K^2*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show (-2 : ℝ) < -1 by norm_num)
    norm_num only [show (-2 : ℝ)+1 = -1 by norm_num,neg_neg,div_one] at H
    have HW := strip2_widthPowerLoss hT hW hK0 hq (by norm_num : (0 : ℝ) ≤ 1)
      (b := 3*m-2) (by linarith) hwidth
    norm_num only [mul_one] at HW
    have HM := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hW (3*m-2))
    have HC := mul_le_mul_of_nonneg_left (wle (3*m-2-2*q) (by dsimp [d]; linarith)) (pow_nonneg hK0 2)
    rw [Real.rpow_two] at HW
    exact HM.trans (HW.trans HC)
  have H7 : W^(4*m-2)*(∫ s in u..v, |s|^(-(5 : ℝ)/2)) ≤ K^3*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show -(5 : ℝ)/2 < -1 by norm_num)
    norm_num only [show -(5 : ℝ)/2+1 = -(3 : ℝ)/2 by norm_num,neg_neg] at H
    have HD : |v|^(-(3 : ℝ)/2)/(3/2) ≤ |v|^(-(3 : ℝ)/2) := div_le_self (by positivity) (by norm_num)
    rw [neg_div] at HD
    have HM := mul_le_mul_of_nonneg_left (H.trans HD) (Real.rpow_nonneg hW (4*m-2))
    have HW := strip2_widthPowerLoss hT hW hK0 hq (by norm_num : (0 : ℝ) ≤ 3/2)
      (b := 4*m-2) (by nlinarith) hwidth
    have eq1 : 2*(3/2 : ℝ) = 3 := by norm_num
    have eq2 : 2*q*(3/2 : ℝ) = 3*q := by ring
    rw [eq1,eq2,Real.rpow_ofNat] at HW
    have HC := mul_le_mul_of_nonneg_left (wle (4*m-2-3*q) (by dsimp [d]; linarith)) (pow_nonneg hK0 3)
    simpa only [neg_div] using HM.trans (HW.trans HC)
  have I1 := (strip2_powerIntegrable huv hv (2*a+(3 : ℝ)/2)).const_mul 3
  have I2 := (strip2_powerIntegrable huv hv (a+(1 : ℝ)/2)).const_mul (W^(m-1-q))
  have I3 := (strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul (W^(2*m-2))
  have I4 := (strip2_powerIntegrable huv hv a).const_mul (W^(m-1))
  have I5 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (3*W^(2*m-1))
  have I6 := (strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (W^(3*m-2))
  have I7 := (strip2_powerIntegrable huv hv (-(5 : ℝ)/2)).const_mul (W^(4*m-2))
  rw [intervalIntegral.integral_add (((((I1.add I2).add I3).add I4).add I5).add I6) I7,
    intervalIntegral.integral_add ((((I1.add I2).add I3).add I4).add I5) I6,
    intervalIntegral.integral_add (((I1.add I2).add I3).add I4) I5,
    intervalIntegral.integral_add ((I1.add I2).add I3) I4,
    intervalIntegral.integral_add (I1.add I2) I3,intervalIntegral.integral_add I1 I2]
  simp only [intervalIntegral.integral_const_mul]
  have hK1 : 1 ≤ K^3 := one_le_pow₀ hK
  have hK2 : K^2 ≤ K^3 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ (3 : ℕ))
  have hK3 : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (by norm_num : 1 ≤ (3 : ℕ))
  have N1 : 0 ≤ |u|^(2*a+(5 : ℝ)/2) := by positivity
  have N2 : 0 ≤ W^d := by positivity
  have C1 := mul_le_mul_of_nonneg_right hK1 N1
  have C2 := mul_le_mul_of_nonneg_right hK1 N2
  have C3 := mul_le_mul_of_nonneg_right hK2 N2
  have C4 := mul_le_mul_of_nonneg_right hK3 N2
  change _ ≤ 12*K^3*(|u|^(2*a+(5 : ℝ)/2)+W^d)
  nlinarith only [H1,H2,H3,H4,H5,H6,H7,C1,C2,C3,C4,N1,N2]

end CriticalCollapse.RrChainD
