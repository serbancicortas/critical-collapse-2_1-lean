module

public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): source curve powers control the complete physical
second-derivative error and the regular Garfinkle remainder after charting. -/
theorem lapseSecond_raw_majorant {Y m K N q Ymax vv E L G : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hN : 0 < N) (hcanon : 2*N*q = 2*N-1) (hYmax : Y ≤ Ymax)
    (hcurve : Y^(2*N) = K*m^(q+2)) (hE : 0 ≤ E) (hL : 0 ≤ L) (_hG : 0 ≤ G)
    (hvv : |vv| ≤ E*m^(q+1)*(Y^(2*N))^(-q-1)+L+
      G*m^(-1/2:ℝ)*(Y^(2*N))^(-3/2:ℝ)) :
    (2*N*Y^(2*N-1))^2*|vv| ≤
      4*N^2*(E*(Ymax/Real.sqrt K)+L*Ymax^(3*N)+G)*Y^(N-2)*m^(-1/2:ℝ) := by
  have hJ2 : (2*N*Y^(2*N-1))^2 = 4*N^2*Y^(4*N-2) := by
    rw [mul_pow,mul_pow,pow_two (Y^(2*N-1)),← Real.rpow_add hY]
    rw [show 2*N-1+(2*N-1) = 4*N-2 by ring]
    ring
  have hyE : Y^(4*N-2)*(Y^(2*N))^(-q-1) = Y^(-1:ℝ) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    nlinarith only [hcanon]
  have hyG : Y^(4*N-2)*(Y^(2*N))^(-3/2:ℝ) = Y^(N-2) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    ring
  have hmE : m^(1/2:ℝ)*m^(q+1) = m^(q+3/2) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hmG : m^(1/2:ℝ)*m^(-1/2:ℝ) = 1 := by
    rw [← Real.rpow_add hm]; norm_num
  have H := mul_le_mul_of_nonneg_left hvv (show 0 ≤ m^(1/2:ℝ)*(2*N*Y^(2*N-1))^2 by positivity)
  have he : m^(1/2:ℝ)*(2*N*Y^(2*N-1))^2*
      (E*m^(q+1)*(Y^(2*N))^(-q-1)+L+G*m^(-1/2:ℝ)*(Y^(2*N))^(-3/2:ℝ)) =
      4*N^2*(E*m^(q+3/2)*Y^(-1:ℝ)+L*m^(1/2:ℝ)*Y^(4*N-2)+G*Y^(N-2)) := by
    rw [hJ2]
    calc
      _ = 4*N^2*(E*(m^(1/2:ℝ)*m^(q+1))*(Y^(4*N-2)*(Y^(2*N))^(-q-1))+
        L*m^(1/2:ℝ)*Y^(4*N-2)+G*(m^(1/2:ℝ)*m^(-1/2:ℝ))*(Y^(4*N-2)*(Y^(2*N))^(-3/2:ℝ))) := by ring
      _ = _ := by rw [hmE,hmG,hyE,hyG,mul_one]
  rw [he] at H
  have Hm := mul_le_mul_of_nonneg_right
    (RiiOwnerB.curve_higher_power_control hY hm hm1 hK hq hYmax hcurve) (by positivity : 0 ≤ Y^(-1:ℝ))
  have hy : Y^(N-1)*Y^(-1:ℝ) = Y^(N-2) := by rw [← Real.rpow_add hY]; congr 1; ring
  rw [mul_assoc,hy] at Hm
  have hyL : Y^(4*N-2) = Y^(3*N)*Y^(N-2) := by rw [← Real.rpow_add hY]; congr 1; ring
  have hml := Real.rpow_le_one hm.le hm1 (by norm_num : (0:ℝ) ≤ 1/2)
  have hyl := Real.rpow_le_rpow hY.le hYmax (by positivity : 0 ≤ 3*N)
  have HL : m^(1/2:ℝ)*Y^(4*N-2) ≤ Ymax^(3*N)*Y^(N-2) := by
    rw [hyL,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hml hyl (by positivity) zero_le_one).trans_eq (one_mul _)) (by positivity)
  have HT : m^(1/2:ℝ)*((2*N*Y^(2*N-1))^2*|vv|) ≤
      4*N^2*(E*(Ymax/Real.sqrt K)+L*Ymax^(3*N)+G)*Y^(N-2) := by
    have HE := mul_le_mul_of_nonneg_left Hm hE
    have HLL := mul_le_mul_of_nonneg_left HL hL
    nlinarith only [H,mul_le_mul_of_nonneg_left (add_le_add HE HLL) (show 0 ≤ 4*N^2 by positivity)]
  have HT' := mul_le_mul_of_nonneg_right HT (show 0 ≤ m^(-1/2:ℝ) by positivity)
  have hcancel : m^(1/2:ℝ)*((2*N*Y^(2*N-1))^2*|vv|)*m^(-1/2:ℝ) =
      (2*N*Y^(2*N-1))^2*|vv| := by
    calc
      _ = (m^(1/2:ℝ)*m^(-1/2:ℝ))*((2*N*Y^(2*N-1))^2*|vv|) := by ring
      _ = _ := by rw [hmG,one_mul]
  simpa only [hcancel] using HT'

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): both differentiated chart terms have the exact
matching-curve order, including the derivative of the Jacobian. -/
theorem lapseSecond_trace_assembly {Y m N fv fvv W T S : ℝ}
    (hY : 0 < Y) (_hm : 0 < m) (hN : 1 ≤ N) (_hT : 0 ≤ T)
    (hfirst : |fv| ≤ T*m^(-1/2:ℝ)*(Y^(2*N))^(-1/2:ℝ))
    (hsecond : (2*N*Y^(2*N-1))^2*|fvv| ≤ S*Y^(N-2)*m^(-1/2:ℝ))
    (hchart : W = -(2*N*(2*N-1)*Y^(2*N-2))*fv+(2*N*Y^(2*N-1))^2*fvv) :
    |W| ≤ (2*N*(2*N-1)*T+S)*Y^(N-2)*m^(-1/2:ℝ) := by
  have hNN : 0 ≤ 2*N-1 := by linarith
  have hYpow : Y^(2*N-2)*(Y^(2*N))^(-1/2:ℝ) = Y^(N-2) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]; congr 1; ring
  have H := mul_le_mul_of_nonneg_left hfirst
    (show 0 ≤ 2*N*(2*N-1)*Y^(2*N-2) by positivity)
  have he : 2*N*(2*N-1)*Y^(2*N-2)*(T*m^(-1/2:ℝ)*(Y^(2*N))^(-1/2:ℝ)) =
      2*N*(2*N-1)*T*Y^(N-2)*m^(-1/2:ℝ) := by
    calc
      _ = 2*N*(2*N-1)*T*(Y^(2*N-2)*(Y^(2*N))^(-1/2:ℝ))*m^(-1/2:ℝ) := by ring
      _ = _ := by rw [hYpow]
  rw [he] at H
  rw [hchart]
  have HH := abs_add_le (-(2*N*(2*N-1)*Y^(2*N-2))*fv) ((2*N*Y^(2*N-1))^2*fvv)
  simp only [abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 2*N*(2*N-1)*Y^(2*N-2) by positivity),
    abs_of_nonneg (sq_nonneg (2*N*Y^(2*N-1)))] at HH
  nlinarith only [HH,H,hsecond]

end CriticalCollapse.B0ChainARecovery.Prio2
