module

public import CriticalCollapse.Proofs.RiiOwnerB.BoundarySecondMajorant
public import CriticalCollapse.Proofs.RiiOwnerC.ChartHigherPartials

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Analytic part of graph node P:main-proposition-region-ii#dV3-phi
(source L.1785): the complete Region I scalar error and the Garfinkle third
jet have the required weighted third chart order on the matching curve. -/
theorem scalarThird_raw_majorant {Y m K N q Ymax R vvv E : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hN : 0 < N) (hcanon : 2*N*q = 2*N-1) (hYmax : Y ≤ Ymax)
    (hcurve : Y^(2*N) = K*m^(q+2)) (hR : R ≤ m) (hE : 0 ≤ E)
    (hpvvv : |vvv| ≤ E*m^(q+1)*(Y^(2*N))^(-q-2)+
      m^(-(1/2):ℝ)*(Y^(2*N))^(-(5/2):ℝ)) :
    Real.sqrt R*(2*N*Y^(2*N-1))^3*|vvv| ≤
      8*N^3*(E*(Ymax/Real.sqrt K)+1)*Y^(N-3) := by
  have hJ : 0 ≤ (2*N*Y^(2*N-1))^3 := by positivity
  have H := mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR) hJ)
    hpvvv (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hJ)
  have hJ3 : (2*N*Y^(2*N-1))^3 = 8*N^3*Y^(6*N-3) := by
    have he : (Y^(2*N-1))^3 = Y^(6*N-3) := by
      rw [← Real.rpow_natCast (Y^(2*N-1)) 3,← Real.rpow_mul hY.le]
      congr 1
      ring
    rw [mul_pow,mul_pow,he]
    norm_num
  have hmP : m^(1/2:ℝ)*m^(q+1) = m^(q+3/2) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hmG : m^(1/2:ℝ)*m^(-(1/2):ℝ) = 1 := by rw [← Real.rpow_add hm]; norm_num
  have hyE : Y^(6*N-3)*(Y^(2*N))^(-q-2) = Y^(-2:ℝ) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    nlinarith only [hcanon]
  have hyG : Y^(6*N-3)*(Y^(2*N))^(-(5/2):ℝ) = Y^(N-3) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    ring
  have he : Real.sqrt m*(2*N*Y^(2*N-1))^3*
      (E*m^(q+1)*(Y^(2*N))^(-q-2)+m^(-(1/2):ℝ)*(Y^(2*N))^(-(5/2):ℝ)) =
      8*N^3*(E*m^(q+3/2)*Y^(-2:ℝ)+Y^(N-3)) := by
    rw [hJ3,Real.sqrt_eq_rpow]
    calc
      _ = 8*N^3*(E*(m^(1/2:ℝ)*m^(q+1))*(Y^(6*N-3)*(Y^(2*N))^(-q-2))+
          (m^(1/2:ℝ)*m^(-(1/2):ℝ))*(Y^(6*N-3)*(Y^(2*N))^(-(5/2):ℝ))) := by ring
      _ = _ := by rw [hmP,hmG,hyE,hyG,one_mul]
  rw [he] at H
  have Hm := mul_le_mul_of_nonneg_right
    (RiiOwnerB.curve_higher_power_control hY hm hm1 hK hq hYmax hcurve)
      (by positivity : 0 ≤ Y^(-2:ℝ))
  have hy : Y^(N-1)*Y^(-2:ℝ) = Y^(N-3) := by rw [← Real.rpow_add hY]; congr 1; ring
  rw [mul_assoc,hy] at Hm
  apply H.trans
  have H' := mul_le_mul_of_nonneg_left Hm hE
  nlinarith only [mul_le_mul_of_nonneg_left H' (show 0 ≤ 8*N^3 by positivity)]

/-- Analytic part of graph node P:main-proposition-region-ii#dV3-phi
(source L.1785). All three chain-rule terms have one common curve weight;
the first/second-scalar bounds and the third-jet bound are retained separately. -/
theorem scalarThird_chart_assembly {Y N R pv rawvv rawvvv pvvv T S Q : ℝ}
    (hY : 0 < Y) (hN : 2 ≤ N) (hT : 0 ≤ T) (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    (hfirst : Real.sqrt R*|pv| ≤ T*Y^(N-1))
    (hsecond : Real.sqrt R*(2*N*Y^(2*N-1))^2*|rawvv| ≤ S*Y^(N-2))
    (hthird : Real.sqrt R*(2*N*Y^(2*N-1))^3*|rawvvv| ≤ Q*Y^(N-3))
    (hchart : pvvv = ((2*N-1)*(2*N-2)/Y^2)*pv -
      (3*(2*N-1)/Y)*(2*N*Y^(2*N-1))^2*rawvv +
      (2*N*Y^(2*N-1))^3*rawvvv) :
    |Real.sqrt R*pvvv| ≤ ((2*N-1)*(2*N-2)*T+3*(2*N-1)*S+Q)*Y^(N-3) := by
  have hJ : 0 ≤ 2*N*Y^(2*N-1) := by positivity
  have hN1 : 0 ≤ 2*N-1 := by linarith only [hN]
  have hN2 : 0 ≤ 2*N-2 := by linarith only [hN]
  have hA : 0 ≤ (2*N-1)*(2*N-2)/Y^2 := by positivity
  have hB : 0 ≤ 3*(2*N-1)/Y := by positivity
  have H := (abs_add_le
    (((2*N-1)*(2*N-2)/Y^2)*pv-(3*(2*N-1)/Y)*(2*N*Y^(2*N-1))^2*rawvv)
    ((2*N*Y^(2*N-1))^3*rawvvv)).trans
    (add_le_add (abs_sub _ _) le_rfl)
  simp only [abs_mul,abs_of_nonneg hA,abs_of_nonneg hB,
    abs_of_nonneg (sq_nonneg (2*N*Y^(2*N-1))),abs_of_nonneg (pow_nonneg hJ 3)] at H
  have H' := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg R)
  have H1 := mul_le_mul_of_nonneg_left hfirst hA
  have H2 := mul_le_mul_of_nonneg_left hsecond hB
  have hpow1 : Y^(N-1)/Y^2 = Y^(N-3) := by
    rw [← Real.rpow_two,← Real.rpow_sub hY]; congr 1; ring
  have hpow2 : Y^(N-2)/Y = Y^(N-3) := by
    conv_lhs => rhs; rw [← Real.rpow_one Y]
    rw [← Real.rpow_sub hY]; congr 1; ring
  have he1 : ((2*N-1)*(2*N-2)/Y^2)*(T*Y^(N-1)) =
      (2*N-1)*(2*N-2)*T*Y^(N-3) := by rw [← hpow1]; ring
  have he2 : (3*(2*N-1)/Y)*(S*Y^(N-2)) = 3*(2*N-1)*S*Y^(N-3) := by
    rw [← hpow2]; ring
  rw [he1] at H1
  rw [he2] at H2
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg R),hchart]
  nlinarith only [H',H1,H2,hthird]

end CriticalCollapse.B0ChainARecovery.Prio3
