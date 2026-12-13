module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdPolynomial
public import CriticalCollapse.Proofs.RrChainD.LapseWeights

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE section 5.2, R4-alg: expand all seven radius/lapse/
scalar products, with the third-lapse lower-endpoint term kept separate.
The identity is valid on the closed zero-width edge. -/
theorem strip2J_fourthRadiusPolynomial {U W a m q : ℝ}
    (hU : 0 < U) (hW : 0 ≤ W) (hm : 4 ≤ m) (hq : q ≤ m/2) :
    let D := U^(a+2)+W^(2*m-1)
    let R2 := U^(2*a+3)+U^(a+2)*W^(m-1-q)+W^(2*m-2)
    let R3 := U^(3*a+4)+U^(a+2)*W^(m-2-q)+W^(2*m-3)
    let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
    let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
    let P3 := U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-q)*U^(a+1)
    let L1 := U^(a+1)+W^(m-1-q)
    let L2 := U^(2*a+2)+W^(m-2-q)
    R3*L1+2*R2*L2+R2*P1^2+4*D*P1*P2+2*U*P2^2+2*U*P1*P3+
      D*(U^(3*a+3)+W^(m-2-q)) =
      13*U^(4*a+5) +
      4*W^(m-q-1)*U^(3*a+4) +
      5*W^(m-q-2)*U^(2*a+3) +
      3*W^(2*m-2*q-3)*U^(a+2) +
      5*W^(2*m-3)*U^(a+1) +
      3*W^(3*m-q-4) +
      4*W^(2*m-2)*U^(2*a+2) +
      8*W^(m-1)*U^(3*a+(7 : ℝ)/2) +
      2*W^(2*m-q-2)*U^(2*a+(5 : ℝ)/2) +
      W^(3*m-q-3)*U^(a+1) +
      6*W^(3*m-3)*U^(a+(1 : ℝ)/2) +
      5*W^(4*m-4)*U^(-1 : ℝ) +
      8*W^(m-2)*U^(2*a+(5 : ℝ)/2) +
      5*W^(2*m-1)*U^(3*a+3) +
      4*W^(3*m-2)*U^(2*a+(3 : ℝ)/2) +
      4*W^(2*m-4) +
      2*W^(m-3)*U^(a+(3 : ℝ)/2) +
      2*W^(2*m-q-3)*U^(a+(3 : ℝ)/2) +
      W^(m-q-2)*U^(a+2) +
      W^(3*m-q-3) := by
  have hw1 : 0 ≤ m-1 := by linarith
  have hw2 : 0 ≤ m-2 := by linarith
  have hw3 : 0 ≤ m-3 := by linarith
  have hw4 : 0 ≤ 2*m-1 := by linarith
  have hw5 : 0 ≤ 2*m-2 := by linarith
  have hw6 : 0 ≤ 2*m-3 := by linarith
  have hw7 : 0 ≤ m-1-q := by linarith
  have hw8 : 0 ≤ m-2-q := by linarith
  let D := W^(0 : ℝ)*U^(a+2)+W^(2*m-1)*U^(0 : ℝ)
  let R2 := W^(0 : ℝ)*U^(2*a+3)+W^(m-1-q)*U^(a+2)+W^(2*m-2)*U^(0 : ℝ)
  let R3 := W^(0 : ℝ)*U^(3*a+4)+W^(m-2-q)*U^(a+2)+W^(2*m-3)*U^(0 : ℝ)
  let P1 := W^(0 : ℝ)*U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
  let P2 := W^(0 : ℝ)*U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
  let P3 := W^(0 : ℝ)*U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-q)*U^(a+1)
  let L1 := W^(0 : ℝ)*U^(a+1)+W^(m-1-q)*U^(0 : ℝ)
  let L2 := W^(0 : ℝ)*U^(2*a+2)+W^(m-2-q)*U^(0 : ℝ)
  have E : R3*L1+2*(R2*L2)+R2*(P1*P1)+4*(D*P1*P2)+
      2*((W^(0 : ℝ)*U^(1 : ℝ))*P2*P2)+2*((W^(0 : ℝ)*U^(1 : ℝ))*P1*P3)+
      D*(W^(0 : ℝ)*U^(3*a+3)+W^(m-2-q)*U^(0 : ℝ)) =
      13*U^(4*a+5) +
      4*W^(m-q-1)*U^(3*a+4) +
      5*W^(m-q-2)*U^(2*a+3) +
      3*W^(2*m-2*q-3)*U^(a+2) +
      5*W^(2*m-3)*U^(a+1) +
      3*W^(3*m-q-4) +
      4*W^(2*m-2)*U^(2*a+2) +
      8*W^(m-1)*U^(3*a+(7 : ℝ)/2) +
      2*W^(2*m-q-2)*U^(2*a+(5 : ℝ)/2) +
      W^(3*m-q-3)*U^(a+1) +
      6*W^(3*m-3)*U^(a+(1 : ℝ)/2) +
      5*W^(4*m-4)*U^(-1 : ℝ) +
      8*W^(m-2)*U^(2*a+(5 : ℝ)/2) +
      5*W^(2*m-1)*U^(3*a+3) +
      4*W^(3*m-2)*U^(2*a+(3 : ℝ)/2) +
      4*W^(2*m-4) +
      2*W^(m-3)*U^(a+(3 : ℝ)/2) +
      2*W^(2*m-q-3)*U^(a+(3 : ℝ)/2) +
      W^(m-q-2)*U^(a+2) +
      W^(3*m-q-3) := by
    dsimp only [D,R2,R3,P1,P2,P3,L1,L2]
    simp only [add_mul,mul_add]
    simp (disch := positivity) only [strip2_powerMonomial_mul hU hW]
    ring_nf
    simp only [Real.rpow_zero,one_mul,mul_one]
    ring
  dsimp only
  convert E using 1
  simp only [D,R2,R3,P1,P2,P3,L1,L2,Real.rpow_zero,mul_one,one_mul,Real.rpow_one]
  ring

/-- STRIP2-CLOSE section 5.2, R4-alg: every fourth-radius product
fits the complete non-loss bracket with a common coefficient. Only one
monomial uses width absorption; all comparisons include W=0. -/
theorem strip2J_fourthRadiusProducts {U W a m K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*U^((1 : ℝ)/2)) :
    let D := U^(a+2)+W^(2*m-1)
    let R2 := U^(2*a+3)+U^(a+2)*W^(m-1-(m/(a+2)))+W^(2*m-2)
    let R3 := U^(3*a+4)+U^(a+2)*W^(m-2-(m/(a+2)))+W^(2*m-3)
    let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
    let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
    let P3 := U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-(m/(a+2)))*U^(a+1)
    let L1 := U^(a+1)+W^(m-1-(m/(a+2)))
    let L2 := U^(2*a+2)+W^(m-2-(m/(a+2)))
    R3*L1+2*R2*L2+R2*P1^2+4*D*P1*P2+2*U*P2^2+2*U*P1*P3+
      D*(U^(3*a+3)+W^(m-2-(m/(a+2)))) ≤
      88*K^2*(U^(4*a+5)+U^(a+2)*W^(m-2-m/(a+2))+W^(m-3)) := by
  let q := m/(a+2)
  let N := U^(4*a+5)+U^(a+2)*W^(m-2-q)+W^(m-3)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have cap0 : U^(4*a+5) ≤ K^2*N := by
    have H : U^(4*a+5) ≤ N := by
      dsimp only [N]
      have h1 : 0 ≤ U^(a+2)*W^(m-2-q) := by positivity
      have h2 := Real.rpow_nonneg hW (m-3)
      linarith only [h1,h2]
    exact H.trans (le_mul_of_one_le_left hN hK2)
  have cap1 : W^(m-2-q)*U^(a+2) ≤ K^2*N := by
    have H : W^(m-2-q)*U^(a+2) ≤ N := by
      dsimp only [N]
      have h1 := Real.rpow_nonneg hU.le (4*a+5)
      have h2 := Real.rpow_nonneg hW (m-3)
      nlinarith only [h1,h2]
    exact H.trans (le_mul_of_one_le_left hN hK2)
  have cap2 : W^(m-3) ≤ K^2*N := by
    have H : W^(m-3) ≤ N := by
      dsimp only [N]
      have h1 := Real.rpow_nonneg hU.le (4*a+5)
      have h2 : 0 ≤ U^(a+2)*W^(m-2-q) := by positivity
      linarith only [h1,h2]
    exact H.trans (le_mul_of_one_le_left hN hK2)
  have upper {b p d e : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b) (hep : e ≤ p)
      (hcap : W^d*U^e ≤ K^2*N) : W^b*U^p ≤ K^2*N := by
    exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge' hW hW1 hd hdb)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hep) (by positivity) (by positivity)).trans hcap
  have H1 : W^(0 : ℝ)*U^(4*a+5) ≤ K^2*N := by
    simpa only [Real.rpow_zero,one_mul] using cap0
  have H2 : W^(m-q-1)*U^(3*a+4) ≤ K^2*N := by
    exact upper (d := m-2-q) (e := a+2) (by linarith) (by linarith) (by linarith) cap1
  have H3 : W^(m-q-2)*U^(2*a+3) ≤ K^2*N := by
    exact upper (d := m-2-q) (e := a+2) (by linarith) (by linarith) (by linarith) cap1
  have H4 : W^(2*m-2*q-3)*U^(a+2) ≤ K^2*N := by
    exact upper (d := m-2-q) (e := a+2) (by linarith) (by linarith) (by linarith) cap1
  have H5 : W^(2*m-3)*U^(a+1) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H6 : W^(3*m-q-4)*U^(0 : ℝ) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H7 : W^(2*m-2)*U^(2*a+2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H8 : W^(m-1)*U^(3*a+(7 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H9 : W^(2*m-q-2)*U^(2*a+(5 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H10 : W^(3*m-q-3)*U^(a+1) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H11 : W^(3*m-3)*U^(a+(1 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H12 : W^(4*m-4)*U^(-1 : ℝ) ≤ K^2*N := by
    have H := strip2_widthPowerLoss hU hW hK0 hq (by norm_num : (0 : ℝ) ≤ 1)
      (b := 4*m-4) (by nlinarith only [hq2,hm]) hwidth
    norm_num at H
    have HW : W^(4*m-4-2*q*1) ≤ W^(m-3) :=
      Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith) (by linarith)
    norm_num only [mul_one] at HW
    have Hcap : K^2*W^(m-3) ≤ K^2*N := by
      have HH : W^(m-3) ≤ N := by
        dsimp only [N]
        have h1 := Real.rpow_nonneg hU.le (4*a+5)
        have h2 : 0 ≤ U^(a+2)*W^(m-2-q) := by positivity
        linarith only [h1,h2]
      exact mul_le_mul_of_nonneg_left HH (sq_nonneg K)
    exact H.trans ((mul_le_mul_of_nonneg_left HW (sq_nonneg K)).trans Hcap)
  have H13 : W^(m-2)*U^(2*a+(5 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H14 : W^(2*m-1)*U^(3*a+3) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H15 : W^(3*m-2)*U^(2*a+(3 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H16 : W^(2*m-4)*U^(0 : ℝ) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H17 : W^(m-3)*U^(a+(3 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H18 : W^(2*m-q-3)*U^(a+(3 : ℝ)/2) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have H19 : W^(m-q-2)*U^(a+2) ≤ K^2*N := by
    exact upper (d := m-2-q) (e := a+2) (by linarith) (by linarith) (by linarith) cap1
  have H20 : W^(3*m-q-3)*U^(0 : ℝ) ≤ K^2*N := by
    apply upper (d := m-3) (e := 0) (by linarith) (by linarith) (by linarith)
    simpa only [Real.rpow_zero,mul_one] using cap2
  have HE := strip2J_fourthRadiusPolynomial (a := a) hU hW hm hq2
  dsimp only at HE ⊢
  rw [HE]
  change 13*U^(4*a+5) +
      4*W^(m-q-1)*U^(3*a+4) +
      5*W^(m-q-2)*U^(2*a+3) +
      3*W^(2*m-2*q-3)*U^(a+2) +
      5*W^(2*m-3)*U^(a+1) +
      3*W^(3*m-q-4) +
      4*W^(2*m-2)*U^(2*a+2) +
      8*W^(m-1)*U^(3*a+(7 : ℝ)/2) +
      2*W^(2*m-q-2)*U^(2*a+(5 : ℝ)/2) +
      W^(3*m-q-3)*U^(a+1) +
      6*W^(3*m-3)*U^(a+(1 : ℝ)/2) +
      5*W^(4*m-4)*U^(-1 : ℝ) +
      8*W^(m-2)*U^(2*a+(5 : ℝ)/2) +
      5*W^(2*m-1)*U^(3*a+3) +
      4*W^(3*m-2)*U^(2*a+(3 : ℝ)/2) +
      4*W^(2*m-4) +
      2*W^(m-3)*U^(a+(3 : ℝ)/2) +
      2*W^(2*m-q-3)*U^(a+(3 : ℝ)/2) +
      W^(m-q-2)*U^(a+2) +
      W^(3*m-q-3) ≤ 88*K^2*N
  simp only [Real.rpow_zero,one_mul,mul_one] at H1 H6 H16 H20
  linarith only [H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,H17,H18,H19,H20,mul_nonneg (sq_nonneg K) hN]

end CriticalCollapse.RrChainD
