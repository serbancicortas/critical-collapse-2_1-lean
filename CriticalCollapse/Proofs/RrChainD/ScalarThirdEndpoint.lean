module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdPolynomial
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdWeights

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): uniform
endpoint control of source monomials 1 through 8. -/
theorem strip2G_scalarThirdEndpoint_lower {U W a m K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*U^((1 : ℝ)/2)) :
      7*U^((3*a+(5 : ℝ)/2)+1)+
      W^(m-(m/(a+2))-2)*U^((a+(1 : ℝ)/2)+1)+
      W^(2*m-3)*U^((-(3 : ℝ)/2)+1)+
      3*W^(m-1)*U^((2*a+1)+1)+
      2*W^(m-(m/(a+2))-1)*U^((2*a+(3 : ℝ)/2)+1)+
      W^(2*m-(m/(a+2))-2)*U^((a)+1)+
      2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1)+
      2*W^(3*m-3)*U^((-2 : ℝ)+1) ≤
    20*K^5*(U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*U^(a+(3 : ℝ)/2)) := by
  let q := m/(a+2)
  let N := U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-q)*U^(a+(3 : ℝ)/2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hK5 : 1 ≤ K^5 := one_le_pow₀ hK
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have cap0 : U^(3*a+(7 : ℝ)/2) ≤ K^5*N := by
    have H : U^(3*a+(7 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hW (m-3), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap1 : W^(m-3) ≤ K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap2 : (W^(m-2-q)*U^(a+(3 : ℝ)/2)) ≤ K^5*N := by
    have H : W^(m-2-q)*U^(a+(3 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2),Real.rpow_nonneg hW (m-3)]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap3 : K^5*W^(m-3) ≤ K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have upper {b p d e : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b) (hep : e ≤ p)
      (hcap : W^d*U^e ≤ K^5*N) : W^b*U^p ≤ K^5*N := by
    exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd hdb)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hep) (by positivity) (by positivity)).trans hcap
  have lower {b p : ℝ} (hp : 0 ≤ -p) (hloss : -p ≤ (5 : ℝ)/2)
      (hb : m-3+2*q*(-p) ≤ b) : W^b*U^p ≤ K^5*N := by
    have HW := strip2_widthPowerLoss hU hW hK0 hq hp
      (b := b) (by linarith only [hb,hm]) hwidth
    have HB := Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith : 0 ≤ m-3)
      (show m-3 ≤ b-2*q*(-p) by linarith)
    have HK : K^(2*(-p)) ≤ K^5 := by
      rw [← Real.rpow_natCast K 5]
      change K^(2*(-p)) ≤ K^(5 : ℝ)
      exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    have HH := (mul_le_mul HK HB (by positivity) (by positivity)).trans cap3
    simpa only [neg_neg] using HW.trans HH
  have H1 : W^(0 : ℝ)*U^((3*a+(5 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := 0) (e := 3*a+(7 : ℝ)/2) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap0
  have H2 : W^(m-q-2 : ℝ)*U^((a+(1 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-2-q) (e := a+(3 : ℝ)/2) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap2
  have H3 : W^(2*m-3 : ℝ)*U^((-(3 : ℝ)/2)+1) ≤ K^5*N := by
    exact lower (by norm_num) (by norm_num) (by nlinarith only [hq2,hm])
  have H4 : W^(m-1 : ℝ)*U^((2*a+1)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H5 : W^(m-q-1 : ℝ)*U^((2*a+(3 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-2-q) (e := a+(3 : ℝ)/2) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap2
  have H6 : W^(2*m-q-2 : ℝ)*U^((a)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H7 : W^(2*m-2 : ℝ)*U^((a-(1 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H8 : W^(3*m-3 : ℝ)*U^((-2 : ℝ)+1) ≤ K^5*N := by
    exact lower (by norm_num) (by norm_num) (by nlinarith only [hq2,hm])
  simp only [Real.rpow_zero,one_mul] at H1
  have HH := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left H1 (by norm_num : (0 : ℝ) ≤ 7)) (mul_le_mul_of_nonneg_left H2 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H3 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H4 (by norm_num : (0 : ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left H5 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left H6 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H7 (by norm_num : (0 : ℝ) ≤ 2))) (mul_le_mul_of_nonneg_left H8 (by norm_num : (0 : ℝ) ≤ 2)))
  have HH' : 19*(K^5*N) ≤ 20*K^5*N := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ K^5) hN0]
  change 7*U^((3*a+(5 : ℝ)/2)+1)+
      W^(m-q-2)*U^((a+(1 : ℝ)/2)+1)+
      W^(2*m-3)*U^((-(3 : ℝ)/2)+1)+
      3*W^(m-1)*U^((2*a+1)+1)+
      2*W^(m-q-1)*U^((2*a+(3 : ℝ)/2)+1)+
      W^(2*m-q-2)*U^((a)+1)+
      2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1)+
      2*W^(3*m-3)*U^((-2 : ℝ)+1) ≤ 20*K^5*N
  apply le_trans (b := 19*(K^5*N)) ?_ HH'
  convert HH using 1 <;> ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): uniform
endpoint control of source monomials 9 through 16. -/
theorem strip2G_scalarThirdEndpoint_upper {U W a m K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*U^((1 : ℝ)/2)) :
      8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1)+
      3*W^(3*m-2)*U^((a-1)+1)+
      W^(m-2)*U^((a)+1)+
      W^(3*m-(m/(a+2))-2)*U^((a-(1 : ℝ)/2)+1)+
      W^(4*m-3)*U^((-(5 : ℝ)/2)+1)+
      4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1)+
      W^(5*m-3)*U^((-3 : ℝ)+1)+
      W^(6*m-3)*U^((-(7 : ℝ)/2)+1) ≤
    20*K^5*(U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*U^(a+(3 : ℝ)/2)) := by
  let q := m/(a+2)
  let N := U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-q)*U^(a+(3 : ℝ)/2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hK5 : 1 ≤ K^5 := one_le_pow₀ hK
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have cap0 : U^(3*a+(7 : ℝ)/2) ≤ K^5*N := by
    have H : U^(3*a+(7 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hW (m-3), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap1 : W^(m-3) ≤ K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap2 : (W^(m-2-q)*U^(a+(3 : ℝ)/2)) ≤ K^5*N := by
    have H : W^(m-2-q)*U^(a+(3 : ℝ)/2) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2),Real.rpow_nonneg hW (m-3)]
    have H' := mul_le_mul_of_nonneg_right hK5 hN0
    nlinarith only [H,H']
  have cap3 : K^5*W^(m-3) ≤ K^5*N := by
    have H : W^(m-3) ≤ N := by
      dsimp [N]
      nlinarith only [Real.rpow_nonneg hU.le (3*a+7/2), mul_nonneg (Real.rpow_nonneg hW (m-2-q)) (Real.rpow_nonneg hU.le (a+3/2))]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have upper {b p d e : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b) (hep : e ≤ p)
      (hcap : W^d*U^e ≤ K^5*N) : W^b*U^p ≤ K^5*N := by
    exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd hdb)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hep) (by positivity) (by positivity)).trans hcap
  have lower {b p : ℝ} (hp : 0 ≤ -p) (hloss : -p ≤ (5 : ℝ)/2)
      (hb : m-3+2*q*(-p) ≤ b) : W^b*U^p ≤ K^5*N := by
    have HW := strip2_widthPowerLoss hU hW hK0 hq hp
      (b := b) (by linarith only [hb,hm]) hwidth
    have HB := Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith : 0 ≤ m-3)
      (show m-3 ≤ b-2*q*(-p) by linarith)
    have HK : K^(2*(-p)) ≤ K^5 := by
      rw [← Real.rpow_natCast K 5]
      change K^(2*(-p)) ≤ K^(5 : ℝ)
      exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    have HH := (mul_le_mul HK HB (by positivity) (by positivity)).trans cap3
    simpa only [neg_neg] using HW.trans HH
  have H9 : W^(2*m-1 : ℝ)*U^((2*a+(1 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H10 : W^(3*m-2 : ℝ)*U^((a-1)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H11 : W^(m-2 : ℝ)*U^((a)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H12 : W^(3*m-q-2 : ℝ)*U^((a-(1 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H13 : W^(4*m-3 : ℝ)*U^((-(5 : ℝ)/2)+1) ≤ K^5*N := by
    exact lower (by norm_num) (by norm_num) (by nlinarith only [hq2,hm])
  have H14 : W^(4*m-2 : ℝ)*U^((a-(3 : ℝ)/2)+1) ≤ K^5*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one,one_mul] using cap1
  have H15 : W^(5*m-3 : ℝ)*U^((-3 : ℝ)+1) ≤ K^5*N := by
    exact lower (by norm_num) (by norm_num) (by nlinarith only [hq2,hm])
  have H16 : W^(6*m-3 : ℝ)*U^((-(7 : ℝ)/2)+1) ≤ K^5*N := by
    exact lower (by norm_num) (by norm_num) (by nlinarith only [hq2,hm])
  have HH := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left H9 (by norm_num : (0 : ℝ) ≤ 8)) (mul_le_mul_of_nonneg_left H10 (by norm_num : (0 : ℝ) ≤ 3))) (mul_le_mul_of_nonneg_left H11 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H12 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H13 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H14 (by norm_num : (0 : ℝ) ≤ 4))) (mul_le_mul_of_nonneg_left H15 (by norm_num : (0 : ℝ) ≤ 1))) (mul_le_mul_of_nonneg_left H16 (by norm_num : (0 : ℝ) ≤ 1)))
  have HH' : 20*(K^5*N) ≤ 20*K^5*N := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ K^5) hN0]
  change 8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1)+
      3*W^(3*m-2)*U^((a-1)+1)+
      W^(m-2)*U^((a)+1)+
      W^(3*m-q-2)*U^((a-(1 : ℝ)/2)+1)+
      W^(4*m-3)*U^((-(5 : ℝ)/2)+1)+
      4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1)+
      W^(5*m-3)*U^((-3 : ℝ)+1)+
      W^(6*m-3)*U^((-(7 : ℝ)/2)+1) ≤ 20*K^5*N
  apply le_trans (b := 20*(K^5*N)) ?_ HH'
  convert HH using 1 <;> ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the complete
shifted source polynomial has a common uniform coefficient. -/
theorem strip2G_scalarThirdShiftedPolynomialBound {U W a m K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*U^((1 : ℝ)/2)) :
      7*U^((3*a+(5 : ℝ)/2)+1)+
      W^(m-(m/(a+2))-2)*U^((a+(1 : ℝ)/2)+1)+
      W^(2*m-3)*U^((-(3 : ℝ)/2)+1)+
      3*W^(m-1)*U^((2*a+1)+1)+
      2*W^(m-(m/(a+2))-1)*U^((2*a+(3 : ℝ)/2)+1)+
      W^(2*m-(m/(a+2))-2)*U^((a)+1)+
      2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1)+
      2*W^(3*m-3)*U^((-2 : ℝ)+1)+
      8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1)+
      3*W^(3*m-2)*U^((a-1)+1)+
      W^(m-2)*U^((a)+1)+
      W^(3*m-(m/(a+2))-2)*U^((a-(1 : ℝ)/2)+1)+
      W^(4*m-3)*U^((-(5 : ℝ)/2)+1)+
      4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1)+
      W^(5*m-3)*U^((-3 : ℝ)+1)+
      W^(6*m-3)*U^((-(7 : ℝ)/2)+1) ≤
    40*K^5*(U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*U^(a+(3 : ℝ)/2)) := by
  have H1 := strip2G_scalarThirdEndpoint_lower hU hU1 hW hW1 hK ha hm hwidth
  have H2 := strip2G_scalarThirdEndpoint_upper hU hU1 hW hW1 hK ha hm hwidth
  convert add_le_add H1 H2 using 1 <;> ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): multiplication
by the current time shifts every source-polynomial time exponent by one. -/
theorem strip2G_scalarThirdPolynomialShift {U W a m q : ℝ} (hU : 0 < U) :
U*(
      7*U^(3*a+(5 : ℝ)/2)+
      W^(m-q-2)*U^(a+(1 : ℝ)/2)+
      W^(2*m-3)*U^(-(3 : ℝ)/2)+
      3*W^(m-1)*U^(2*a+1)+
      2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2)+
      W^(2*m-q-2)*U^(a)+
      2*W^(2*m-2)*U^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*U^(-2 : ℝ)+
      8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*U^(a-1)+
      W^(m-2)*U^(a)+
      W^(3*m-q-2)*U^(a-(1 : ℝ)/2)+
      W^(4*m-3)*U^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*U^(a-(3 : ℝ)/2)+
      W^(5*m-3)*U^(-3 : ℝ)+
      W^(6*m-3)*U^(-(7 : ℝ)/2)) =
      7*U^((3*a+(5 : ℝ)/2)+1)+
      W^(m-q-2)*U^((a+(1 : ℝ)/2)+1)+
      W^(2*m-3)*U^((-(3 : ℝ)/2)+1)+
      3*W^(m-1)*U^((2*a+1)+1)+
      2*W^(m-q-1)*U^((2*a+(3 : ℝ)/2)+1)+
      W^(2*m-q-2)*U^((a)+1)+
      2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1)+
      2*W^(3*m-3)*U^((-2 : ℝ)+1)+
      8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1)+
      3*W^(3*m-2)*U^((a-1)+1)+
      W^(m-2)*U^((a)+1)+
      W^(3*m-q-2)*U^((a-(1 : ℝ)/2)+1)+
      W^(4*m-3)*U^((-(5 : ℝ)/2)+1)+
      4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1)+
      W^(5*m-3)*U^((-3 : ℝ)+1)+
      W^(6*m-3)*U^((-(7 : ℝ)/2)+1) := by
  have E1 : U*(7*U^(3*a+(5 : ℝ)/2)) = 7*U^((3*a+(5 : ℝ)/2)+1) := by
    calc
      _ = 7*(U^(3*a+(5 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E2 : U*(W^(m-q-2)*U^(a+(1 : ℝ)/2)) = W^(m-q-2)*U^((a+(1 : ℝ)/2)+1) := by
    calc
      _ = W^(m-q-2)*(U^(a+(1 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E3 : U*(W^(2*m-3)*U^(-(3 : ℝ)/2)) = W^(2*m-3)*U^((-(3 : ℝ)/2)+1) := by
    calc
      _ = W^(2*m-3)*(U^(-(3 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E4 : U*(3*W^(m-1)*U^(2*a+1)) = 3*W^(m-1)*U^((2*a+1)+1) := by
    calc
      _ = 3*W^(m-1)*(U^(2*a+1)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E5 : U*(2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2)) = 2*W^(m-q-1)*U^((2*a+(3 : ℝ)/2)+1) := by
    calc
      _ = 2*W^(m-q-1)*(U^(2*a+(3 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E6 : U*(W^(2*m-q-2)*U^(a)) = W^(2*m-q-2)*U^((a)+1) := by
    calc
      _ = W^(2*m-q-2)*(U^(a)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E7 : U*(2*W^(2*m-2)*U^(a-(1 : ℝ)/2)) = 2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1) := by
    calc
      _ = 2*W^(2*m-2)*(U^(a-(1 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E8 : U*(2*W^(3*m-3)*U^(-2 : ℝ)) = 2*W^(3*m-3)*U^((-2 : ℝ)+1) := by
    calc
      _ = 2*W^(3*m-3)*(U^(-2 : ℝ)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E9 : U*(8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)) = 8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1) := by
    calc
      _ = 8*W^(2*m-1)*(U^(2*a+(1 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E10 : U*(3*W^(3*m-2)*U^(a-1)) = 3*W^(3*m-2)*U^((a-1)+1) := by
    calc
      _ = 3*W^(3*m-2)*(U^(a-1)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E11 : U*(W^(m-2)*U^(a)) = W^(m-2)*U^((a)+1) := by
    calc
      _ = W^(m-2)*(U^(a)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E12 : U*(W^(3*m-q-2)*U^(a-(1 : ℝ)/2)) = W^(3*m-q-2)*U^((a-(1 : ℝ)/2)+1) := by
    calc
      _ = W^(3*m-q-2)*(U^(a-(1 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E13 : U*(W^(4*m-3)*U^(-(5 : ℝ)/2)) = W^(4*m-3)*U^((-(5 : ℝ)/2)+1) := by
    calc
      _ = W^(4*m-3)*(U^(-(5 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E14 : U*(4*W^(4*m-2)*U^(a-(3 : ℝ)/2)) = 4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1) := by
    calc
      _ = 4*W^(4*m-2)*(U^(a-(3 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E15 : U*(W^(5*m-3)*U^(-3 : ℝ)) = W^(5*m-3)*U^((-3 : ℝ)+1) := by
    calc
      _ = W^(5*m-3)*(U^(-3 : ℝ)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have E16 : U*(W^(6*m-3)*U^(-(7 : ℝ)/2)) = W^(6*m-3)*U^((-(7 : ℝ)/2)+1) := by
    calc
      _ = W^(6*m-3)*(U^(-(7 : ℝ)/2)*U^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]
  have HE : U*(
      7*U^(3*a+(5 : ℝ)/2)+
      W^(m-q-2)*U^(a+(1 : ℝ)/2)+
      W^(2*m-3)*U^(-(3 : ℝ)/2)+
      3*W^(m-1)*U^(2*a+1)+
      2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2)+
      W^(2*m-q-2)*U^(a)+
      2*W^(2*m-2)*U^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*U^(-2 : ℝ)+
      8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*U^(a-1)+
      W^(m-2)*U^(a)+
      W^(3*m-q-2)*U^(a-(1 : ℝ)/2)+
      W^(4*m-3)*U^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*U^(a-(3 : ℝ)/2)+
      W^(5*m-3)*U^(-3 : ℝ)+
      W^(6*m-3)*U^(-(7 : ℝ)/2)) =
      7*U^((3*a+(5 : ℝ)/2)+1)+
      W^(m-q-2)*U^((a+(1 : ℝ)/2)+1)+
      W^(2*m-3)*U^((-(3 : ℝ)/2)+1)+
      3*W^(m-1)*U^((2*a+1)+1)+
      2*W^(m-q-1)*U^((2*a+(3 : ℝ)/2)+1)+
      W^(2*m-q-2)*U^((a)+1)+
      2*W^(2*m-2)*U^((a-(1 : ℝ)/2)+1)+
      2*W^(3*m-3)*U^((-2 : ℝ)+1)+
      8*W^(2*m-1)*U^((2*a+(1 : ℝ)/2)+1)+
      3*W^(3*m-2)*U^((a-1)+1)+
      W^(m-2)*U^((a)+1)+
      W^(3*m-q-2)*U^((a-(1 : ℝ)/2)+1)+
      W^(4*m-3)*U^((-(5 : ℝ)/2)+1)+
      4*W^(4*m-2)*U^((a-(3 : ℝ)/2)+1)+
      W^(5*m-3)*U^((-3 : ℝ)+1)+
      W^(6*m-3)*U^((-(7 : ℝ)/2)+1) := by
    calc
      _ = U*(7*U^(3*a+(5 : ℝ)/2))+U*(W^(m-q-2)*U^(a+(1 : ℝ)/2))+U*(W^(2*m-3)*U^(-(3 : ℝ)/2))+U*(3*W^(m-1)*U^(2*a+1))+U*(2*W^(m-q-1)*U^(2*a+(3 : ℝ)/2))+U*(W^(2*m-q-2)*U^(a))+U*(2*W^(2*m-2)*U^(a-(1 : ℝ)/2))+U*(2*W^(3*m-3)*U^(-2 : ℝ))+U*(8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2))+U*(3*W^(3*m-2)*U^(a-1))+U*(W^(m-2)*U^(a))+U*(W^(3*m-q-2)*U^(a-(1 : ℝ)/2))+U*(W^(4*m-3)*U^(-(5 : ℝ)/2))+U*(4*W^(4*m-2)*U^(a-(3 : ℝ)/2))+U*(W^(5*m-3)*U^(-3 : ℝ))+U*(W^(6*m-3)*U^(-(7 : ℝ)/2)) := by ring
      _ = _ := by rw [E1,E2,E3,E4,E5,E6,E7,E8,E9,E10,E11,E12,E13,E14,E15,E16]
  exact HE

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the complete
current-time source polynomial controls the G4-phi radius corrections. -/
theorem strip2G_scalarThirdPolynomialEndpoint {U W a m K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*U^((1 : ℝ)/2)) :
    U*(
      7*U^(3*a+(5 : ℝ)/2)+
      W^(m-(m/(a+2))-2)*U^(a+(1 : ℝ)/2)+
      W^(2*m-3)*U^(-(3 : ℝ)/2)+
      3*W^(m-1)*U^(2*a+1)+
      2*W^(m-(m/(a+2))-1)*U^(2*a+(3 : ℝ)/2)+
      W^(2*m-(m/(a+2))-2)*U^(a)+
      2*W^(2*m-2)*U^(a-(1 : ℝ)/2)+
      2*W^(3*m-3)*U^(-2 : ℝ)+
      8*W^(2*m-1)*U^(2*a+(1 : ℝ)/2)+
      3*W^(3*m-2)*U^(a-1)+
      W^(m-2)*U^(a)+
      W^(3*m-(m/(a+2))-2)*U^(a-(1 : ℝ)/2)+
      W^(4*m-3)*U^(-(5 : ℝ)/2)+
      4*W^(4*m-2)*U^(a-(3 : ℝ)/2)+
      W^(5*m-3)*U^(-3 : ℝ)+
      W^(6*m-3)*U^(-(7 : ℝ)/2)) ≤
      40*K^5*(U^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*U^(a+(3 : ℝ)/2)) := by
  rw [strip2G_scalarThirdPolynomialShift hU]
  exact strip2G_scalarThirdShiftedPolynomialBound hU hU1 hW hW1 hK ha hm hwidth

end CriticalCollapse.RrChainD
