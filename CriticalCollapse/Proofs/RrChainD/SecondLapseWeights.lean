module

public import CriticalCollapse.Proofs.RrChainD.LapseWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph nodes STRIP2-G/STRIP2-J (STRIP2-CLOSE sections 4.4--5.2):
a width power absorbs an arbitrary nonnegative time loss, retaining the
exact coefficient and including the zero outgoing edge. -/
theorem strip2_widthPowerLoss {T W q b loss K : ℝ}
    (hT : 0 < T) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hloss : 0 ≤ loss) (hb : 2*q*loss ≤ b)
    (hwidth : W^q ≤ K*T^((1 : ℝ)/2)) :
    W^b*T^(-loss) ≤ K^(2*loss)*W^(b-2*q*loss) := by
  have H := Real.rpow_le_rpow (Real.rpow_nonneg hW q) hwidth (by positivity : 0 ≤ 2*loss)
  rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hW,
    ← Real.rpow_mul hT.le] at H
  have et : (1/2 : ℝ)*(2*loss) = loss := by ring
  have ew : q*(2*loss) = 2*q*loss := by ring
  rw [et,ew] at H
  have he : W^b = W^(b-2*q*loss)*W^(2*q*loss) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) (by positivity)]
    congr 1
    ring
  have hTloss : T^loss*T^(-loss) = 1 := by rw [← Real.rpow_add hT]; simp
  calc
    _ = W^(b-2*q*loss)*W^(2*q*loss)*T^(-loss) := by rw [he]
    _ ≤ W^(b-2*q*loss)*(K^(2*loss)*T^loss)*T^(-loss) := by gcongr
    _ = K^(2*loss)*W^(b-2*q*loss)*(T^loss*T^(-loss)) := by ring
    _ = _ := by rw [hTloss,mul_one]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, L2715): integrate
all seven expanded second-lapse source monomials with their exact time
powers. The coefficient is uniform in both cone scales and includes the
zero spatial edge. -/
theorem strip2G_secondLapsePolynomialIntegral {u v W a m K : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hK : 1 ≤ K)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*|v|^((1 : ℝ)/2)) :
    (∫ s in u..v,
      4*|s|^(2*a+1)+3*W^(m-1)*|s|^(a-(1 : ℝ)/2)+W^(2*m-2)*|s|^(-2 : ℝ)+
      W^(2*m-1)*|s|^(a-1)+W^(3*m-2)*|s|^(-(5 : ℝ)/2)+
      W^(m-2)*|s|^(-(3 : ℝ)/2)+W^(m-1-m/(a+2))*|s|^a) ≤
      10*K^3*(|u|^(2*a+2)+W^(m-2-m/(a+2))) := by
  let q := m/(a+2)
  let d := m-2-q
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
  have H1 : 4*(∫ s in u..v, |s|^(2*a+1)) ≤ 4*|u|^(2*a+2) := by
    have H := hunit (2*a+1) (by linarith)
    have he : 2*a+1+1 = 2*a+2 := by ring
    rw [he] at H
    linarith only [H]
  have H2 : 3*W^(m-1)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2)) ≤ 3*W^d := by
    have H := (hunit (a-(1 : ℝ)/2) (by linarith)).trans
      (Real.rpow_le_one hU.le hU1 (by linarith))
    have HH := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 3*W^(m-1))
    have HW := wle (m-1) (by dsimp [d]; linarith)
    nlinarith only [HH,HW]
  have H3 : W^(2*m-2)*(∫ s in u..v, |s|^(-2 : ℝ)) ≤ K^2*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show (-2 : ℝ) < -1 by norm_num)
    norm_num only [show (-2 : ℝ)+1 = -1 by norm_num,neg_neg,div_one] at H
    have HW := strip2_widthPowerLoss hT hW hK0 hq (by norm_num : (0 : ℝ) ≤ 1)
      (b := 2*m-2) (by linarith) hwidth
    norm_num only [mul_one] at HW
    have HM := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hW (2*m-2))
    have HC := mul_le_mul_of_nonneg_left (wle (2*m-2-2*q) (by dsimp [d]; linarith))
      (pow_nonneg hK0 2)
    rw [Real.rpow_two] at HW
    exact HM.trans (HW.trans HC)
  have H4 : W^(2*m-1)*(∫ s in u..v, |s|^(a-1)) ≤ 2*W^d := by
    have H := strip2_powerIntegralUpper huv hv (show -1 < a-1 by linarith)
    have he : a-1+1 = a := by ring
    rw [he] at H
    have HD : |u|^a/a ≤ 2*|u|^a := by
      apply (div_le_iff₀ (by linarith : 0 < a)).mpr
      nlinarith only [Real.rpow_nonneg hU.le a,ha]
    have HH := H.trans (HD.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_one hU.le hU1 (by linarith)) (by norm_num)))
    have HM := mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hW (2*m-1))
    have HW := wle (2*m-1) (by dsimp [d]; linarith)
    nlinarith only [HM,HW]
  have H5 : W^(3*m-2)*(∫ s in u..v, |s|^(-(5 : ℝ)/2)) ≤ K^3*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show -(5 : ℝ)/2 < -1 by norm_num)
    norm_num only [show -(5 : ℝ)/2+1 = -(3 : ℝ)/2 by norm_num,neg_neg] at H
    have HD : |v|^(-(3 : ℝ)/2)/(3/2) ≤ |v|^(-(3 : ℝ)/2) :=
      div_le_self (by positivity) (by norm_num)
    rw [neg_div] at HD
    have HM := mul_le_mul_of_nonneg_left (H.trans HD) (Real.rpow_nonneg hW (3*m-2))
    have HW := strip2_widthPowerLoss hT hW hK0 hq (by norm_num : (0 : ℝ) ≤ 3/2)
      (b := 3*m-2) (by nlinarith) hwidth
    have eq1 : 2*(3/2 : ℝ) = 3 := by norm_num
    have eq2 : 2*q*(3/2 : ℝ) = 3*q := by ring
    rw [eq1,eq2,Real.rpow_ofNat] at HW
    have HC := mul_le_mul_of_nonneg_left (wle (3*m-2-3*q) (by dsimp [d]; linarith)) (pow_nonneg hK0 3)
    simpa only [neg_div] using HM.trans (HW.trans HC)
  have H6 : W^(m-2)*(∫ s in u..v, |s|^(-(3 : ℝ)/2)) ≤ 2*K*W^d := by
    have H := strip2_powerIntegralLowerScale huv hv (show -(3 : ℝ)/2 < -1 by norm_num)
    norm_num only [show -(3 : ℝ)/2+1 = -(1 : ℝ)/2 by norm_num,neg_neg] at H
    have HW := strip2_widthHalfLoss hT hW hq (by linarith : q ≤ m-2) hwidth
    have HM := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hW (m-2))
    change _ ≤ 2*K*W^(m-2-q)
    nlinarith only [HM,HW]
  have H7 : W^(m-1-q)*(∫ s in u..v, |s|^a) ≤ W^d := by
    have H := (hunit a (by linarith)).trans (Real.rpow_le_one hU.le hU1 (by linarith))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hW _) H).trans (wle _ (by dsimp [d]; linarith))
  have I1 := (strip2_powerIntegrable huv hv (2*a+1)).const_mul 4
  have I2 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (3*W^(m-1))
  have I3 := (strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (W^(2*m-2))
  have I4 := (strip2_powerIntegrable huv hv (a-1)).const_mul (W^(2*m-1))
  have I5 := (strip2_powerIntegrable huv hv (-(5 : ℝ)/2)).const_mul (W^(3*m-2))
  have I6 := (strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul (W^(m-2))
  have I7 := (strip2_powerIntegrable huv hv a).const_mul (W^(m-1-q))
  rw [intervalIntegral.integral_add (((((I1.add I2).add I3).add I4).add I5).add I6) I7,
    intervalIntegral.integral_add ((((I1.add I2).add I3).add I4).add I5) I6,
    intervalIntegral.integral_add (((I1.add I2).add I3).add I4) I5,
    intervalIntegral.integral_add ((I1.add I2).add I3) I4,
    intervalIntegral.integral_add (I1.add I2) I3,intervalIntegral.integral_add I1 I2]
  simp only [intervalIntegral.integral_const_mul]
  have hK1 : 1 ≤ K^3 := one_le_pow₀ hK
  have hK2 : K^2 ≤ K^3 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ (3 : ℕ))
  have hK3 : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (by norm_num : 1 ≤ (3 : ℕ))
  have N1 : 0 ≤ |u|^(2*a+2) := by positivity
  have N2 : 0 ≤ W^d := by positivity
  change _ ≤ 10*K^3*(|u|^(2*a+2)+W^d)
  nlinarith only [H1,H2,H3,H4,H5,H6,H7,N1,N2,
    mul_le_mul_of_nonneg_right hK1 N1,mul_le_mul_of_nonneg_right hK1 N2,
    mul_le_mul_of_nonneg_right hK2 N2,mul_le_mul_of_nonneg_right hK3 N2]

end CriticalCollapse.RrChainD
