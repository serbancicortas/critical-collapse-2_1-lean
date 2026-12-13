module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): all sixteen
third-scalar source monomials integrate to the full G4-phi square-root
weight. The constant is independent of the two cone scales; every
negative-time endpoint contribution is retained before width absorption. -/
theorem strip2G_scalarThirdPolynomialIntegral {u v W a m K : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hU1 : |u| ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hK : 1 ≤ K)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*|v|^((1 : ℝ)/2)) :
    (∫ s in u..v,
      7*|s|^(3*a+(5 : ℝ)/2)+
      W^(m-(m/(a+2))-2)*|s|^(a+(1 : ℝ)/2)+
      W^(2*m-3)*|s|^(-(3 : ℝ)/2)+
      3*W^(m-1)*|s|^(2*a+1)+
      2*W^(m-(m/(a+2))-1)*|s|^(2*a+(3 : ℝ)/2)+
      W^(2*m-(m/(a+2))-2)*|s|^(a)+
      2*W^(2*m-2)*|s|^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*|s|^(-2 : ℝ)+
      8*W^(2*m-1)*|s|^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*|s|^(a-1)+
      W^(m-2)*|s|^(a)+
      W^(3*m-(m/(a+2))-2)*|s|^(a-(1 : ℝ)/2)+
      W^(4*m-3)*|s|^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*|s|^(a-(3 : ℝ)/2)+
      W^(5*m-3)*|s|^(-3 : ℝ)+
      W^(6*m-3)*|s|^(-(7 : ℝ)/2)) ≤
      160*K^5*(|u|^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*|u|^(a+(3 : ℝ)/2)) := by
  let q := m/(a+2)
  let N := |u|^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-q)*|u|^(a+(3 : ℝ)/2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hK5 : 1 ≤ K^5 := one_le_pow₀ hK
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have cap0 : 4*|u|^(3*a+(7 : ℝ)/2) ≤ 4*K^5*N := by
    have H : |u|^(3*a+(7 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hW (m-3), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg (abs_nonneg u) (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap1 : 4*W^(m-3) ≤ 4*K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg (abs_nonneg u) (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg (abs_nonneg u) (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap2 : 4*(W^(m-2-q)*|u|^(a+(3 : ℝ)/2)) ≤ 4*K^5*N := by
    have H : W^(m-2-q)*|u|^(a+(3 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg (abs_nonneg u) (3*a+7/2),Real.rpow_nonneg hW (m-3)]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap3 : 4*K^5*W^(m-3) ≤ 4*K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg (abs_nonneg u) (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg (abs_nonneg u) (a+3/2))]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have H1 : (∫ s in u..v, |s|^(3*a+(5 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := 3*a+(5 : ℝ)/2) (b := 0) (d := 0) (e := 3*a+(7 : ℝ)/2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,one_mul] at H
    exact H.trans cap0
  have H2 : W^(m-q-2)*(∫ s in u..v, |s|^(a+(1 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a+(1 : ℝ)/2) (b := m-q-2) (d := m-2-q) (e := a+(3 : ℝ)/2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact H.trans cap2
  have H3 : W^(2*m-3)*(∫ s in u..v, |s|^(-(3 : ℝ)/2)) ≤ 4*K^5*N := by
    exact (strip2_weightedPowerIntegralLower huv hv hW hW1 hK hq
      (d := m-3) (by linarith) (by norm_num) (by norm_num)
      (by nlinarith only [hq2,hm]) hwidth).trans cap3
  have H4 : W^(m-1)*(∫ s in u..v, |s|^(2*a+1)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := 2*a+1) (b := m-1) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H5 : W^(m-q-1)*(∫ s in u..v, |s|^(2*a+(3 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := 2*a+(3 : ℝ)/2) (b := m-q-1) (d := m-2-q) (e := a+(3 : ℝ)/2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact H.trans cap2
  have H6 : W^(2*m-q-2)*(∫ s in u..v, |s|^(a)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a) (b := 2*m-q-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H7 : W^(2*m-2)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a-(1 : ℝ)/2) (b := 2*m-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H8 : W^(3*m-3)*(∫ s in u..v, |s|^(-2 : ℝ)) ≤ 4*K^5*N := by
    exact (strip2_weightedPowerIntegralLower huv hv hW hW1 hK hq
      (d := m-3) (by linarith) (by norm_num) (by norm_num)
      (by nlinarith only [hq2,hm]) hwidth).trans cap3
  have H9 : W^(2*m-1)*(∫ s in u..v, |s|^(2*a+(1 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := 2*a+(1 : ℝ)/2) (b := 2*m-1) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H10 : W^(3*m-2)*(∫ s in u..v, |s|^(a-1)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a-1) (b := 3*m-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H11 : W^(m-2)*(∫ s in u..v, |s|^(a)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a) (b := m-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H12 : W^(3*m-q-2)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a-(1 : ℝ)/2) (b := 3*m-q-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H13 : W^(4*m-3)*(∫ s in u..v, |s|^(-(5 : ℝ)/2)) ≤ 4*K^5*N := by
    exact (strip2_weightedPowerIntegralLower huv hv hW hW1 hK hq
      (d := m-3) (by linarith) (by norm_num) (by norm_num)
      (by nlinarith only [hq2,hm]) hwidth).trans cap3
  have H14 : W^(4*m-2)*(∫ s in u..v, |s|^(a-(3 : ℝ)/2)) ≤ 4*K^5*N := by
    have H := strip2_weightedPowerIntegralUpper huv hv hU1 hW hW1
      (p := a-(3 : ℝ)/2) (b := 4*m-2) (d := m-3) (e := 0)
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Real.rpow_zero,mul_one] at H
    exact H.trans cap1
  have H15 : W^(5*m-3)*(∫ s in u..v, |s|^(-3 : ℝ)) ≤ 4*K^5*N := by
    exact (strip2_weightedPowerIntegralLower huv hv hW hW1 hK hq
      (d := m-3) (by linarith) (by norm_num) (by norm_num)
      (by nlinarith only [hq2,hm]) hwidth).trans cap3
  have H16 : W^(6*m-3)*(∫ s in u..v, |s|^(-(7 : ℝ)/2)) ≤ 4*K^5*N := by
    exact (strip2_weightedPowerIntegralLower huv hv hW hW1 hK hq
      (d := m-3) (by linarith) (by norm_num) (by norm_num)
      (by nlinarith only [hq2,hm]) hwidth).trans cap3
  have i1 := (strip2_powerIntegrable huv hv (3*a+(5 : ℝ)/2)).const_mul 7
  have i2 := (strip2_powerIntegrable huv hv (a+(1 : ℝ)/2)).const_mul (W^(m-q-2))
  have i3 := (strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul (W^(2*m-3))
  have i4 := (strip2_powerIntegrable huv hv (2*a+1)).const_mul (3*W^(m-1))
  have i5 := (strip2_powerIntegrable huv hv (2*a+(3 : ℝ)/2)).const_mul (2*W^(m-q-1))
  have i6 := (strip2_powerIntegrable huv hv (a)).const_mul (W^(2*m-q-2))
  have i7 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (2*W^(2*m-2))
  have i8 := (strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (2*W^(3*m-3))
  have i9 := (strip2_powerIntegrable huv hv (2*a+(1 : ℝ)/2)).const_mul (8*W^(2*m-1))
  have i10 := (strip2_powerIntegrable huv hv (a-1)).const_mul (3*W^(3*m-2))
  have i11 := (strip2_powerIntegrable huv hv (a)).const_mul (W^(m-2))
  have i12 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (W^(3*m-q-2))
  have i13 := (strip2_powerIntegrable huv hv (-(5 : ℝ)/2)).const_mul (W^(4*m-3))
  have i14 := (strip2_powerIntegrable huv hv (a-(3 : ℝ)/2)).const_mul (4*W^(4*m-2))
  have i15 := (strip2_powerIntegrable huv hv (-3 : ℝ)).const_mul (W^(5*m-3))
  have i16 := (strip2_powerIntegrable huv hv (-(7 : ℝ)/2)).const_mul (W^(6*m-3))
  have IE : (∫ s in u..v,
      7*|s|^(3*a+(5 : ℝ)/2)+
      W^(m-q-2)*|s|^(a+(1 : ℝ)/2)+
      W^(2*m-3)*|s|^(-(3 : ℝ)/2)+
      3*W^(m-1)*|s|^(2*a+1)+
      2*W^(m-q-1)*|s|^(2*a+(3 : ℝ)/2)+
      W^(2*m-q-2)*|s|^(a)+
      2*W^(2*m-2)*|s|^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*|s|^(-2 : ℝ)+
      8*W^(2*m-1)*|s|^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*|s|^(a-1)+
      W^(m-2)*|s|^(a)+
      W^(3*m-q-2)*|s|^(a-(1 : ℝ)/2)+
      W^(4*m-3)*|s|^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*|s|^(a-(3 : ℝ)/2)+
      W^(5*m-3)*|s|^(-3 : ℝ)+
      W^(6*m-3)*|s|^(-(7 : ℝ)/2)) =
      7*(∫ s in u..v, |s|^(3*a+(5 : ℝ)/2))+
      W^(m-q-2)*(∫ s in u..v, |s|^(a+(1 : ℝ)/2))+
      W^(2*m-3)*(∫ s in u..v, |s|^(-(3 : ℝ)/2))+
      3*W^(m-1)*(∫ s in u..v, |s|^(2*a+1))+
      2*W^(m-q-1)*(∫ s in u..v, |s|^(2*a+(3 : ℝ)/2))+
      W^(2*m-q-2)*(∫ s in u..v, |s|^(a))+
      2*W^(2*m-2)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2))+
      2*W^(3*m-3)*(∫ s in u..v, |s|^(-2 : ℝ))+
      8*W^(2*m-1)*(∫ s in u..v, |s|^(2*a+(1 : ℝ)/2))+
      3*W^(3*m-2)*(∫ s in u..v, |s|^(a-1))+
      W^(m-2)*(∫ s in u..v, |s|^(a))+
      W^(3*m-q-2)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2))+
      W^(4*m-3)*(∫ s in u..v, |s|^(-(5 : ℝ)/2))+
      4*W^(4*m-2)*(∫ s in u..v, |s|^(a-(3 : ℝ)/2))+
      W^(5*m-3)*(∫ s in u..v, |s|^(-3 : ℝ))+
      W^(6*m-3)*(∫ s in u..v, |s|^(-(7 : ℝ)/2)) := by
    rw [intervalIntegral.integral_add ((((((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11).add i12).add i13).add i14).add i15) i16]
    rw [intervalIntegral.integral_add (((((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11).add i12).add i13).add i14) i15]
    rw [intervalIntegral.integral_add ((((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11).add i12).add i13) i14]
    rw [intervalIntegral.integral_add (((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11).add i12) i13]
    rw [intervalIntegral.integral_add ((((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10).add i11) i12]
    rw [intervalIntegral.integral_add (((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9).add i10) i11]
    rw [intervalIntegral.integral_add ((((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8).add i9) i10]
    rw [intervalIntegral.integral_add (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8) i9]
    rw [intervalIntegral.integral_add ((((((i1.add i2).add i3).add i4).add i5).add i6).add i7) i8]
    rw [intervalIntegral.integral_add (((((i1.add i2).add i3).add i4).add i5).add i6) i7]
    rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6]
    rw [intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5]
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4]
    rw [intervalIntegral.integral_add (i1.add i2) i3]
    rw [intervalIntegral.integral_add i1 i2]
    simp only [intervalIntegral.integral_const_mul]
  change (∫ s in u..v,
      7*|s|^(3*a+(5 : ℝ)/2)+
      W^(m-q-2)*|s|^(a+(1 : ℝ)/2)+
      W^(2*m-3)*|s|^(-(3 : ℝ)/2)+
      3*W^(m-1)*|s|^(2*a+1)+
      2*W^(m-q-1)*|s|^(2*a+(3 : ℝ)/2)+
      W^(2*m-q-2)*|s|^(a)+
      2*W^(2*m-2)*|s|^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*|s|^(-2 : ℝ)+
      8*W^(2*m-1)*|s|^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*|s|^(a-1)+
      W^(m-2)*|s|^(a)+
      W^(3*m-q-2)*|s|^(a-(1 : ℝ)/2)+
      W^(4*m-3)*|s|^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*|s|^(a-(3 : ℝ)/2)+
      W^(5*m-3)*|s|^(-3 : ℝ)+
      W^(6*m-3)*|s|^(-(7 : ℝ)/2)) ≤ 160*K^5*N
  rw [IE]
  linarith only [H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,mul_nonneg (by positivity : 0 ≤ K^5) hN0]

end CriticalCollapse.RrChainD
