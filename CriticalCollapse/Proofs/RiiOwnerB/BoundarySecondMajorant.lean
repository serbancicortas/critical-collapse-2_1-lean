module

public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the full Region I second-scalar error and Garfinkle term have precisely
the required weighted chart order on the actual matching curve. -/
theorem boundarySecond_raw_majorant {Y m K N q Ymax R vv E : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hq : 0 ≤ q)
    (hN : 0 < N) (hcanon : 2*N*q = 2*N-1) (hYmax : Y ≤ Ymax)
    (hcurve : Y^(2*N) = K*m^(q+2)) (hR : R ≤ m) (hE : 0 ≤ E)
    (hpvv : |vv| ≤ E*R*m^q*(Y^(2*N))^(-q-1)+m^(-(1/2):ℝ)*(Y^(2*N))^(-(3/2):ℝ)) :
    Real.sqrt R*(2*N*Y^(2*N-1))^2*|vv| ≤
      4*N^2*(E*(Ymax/Real.sqrt K)+1)*Y^(N-2) := by
  have hJ : 0 ≤ (2*N*Y^(2*N-1))^2 := sq_nonneg _
  have Hraw := hpvv.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR hE) (by positivity)) (by positivity)) le_rfl)
  have H := mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hR) hJ)
    Hraw (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hJ)
  have hJ2 : (2*N*Y^(2*N-1))^2 = 4*N^2*Y^(4*N-2) := by
    rw [mul_pow,mul_pow,pow_two (Y^(2*N-1)),← Real.rpow_add hY]
    rw [show 2*N-1+(2*N-1) = 4*N-2 by ring]
    ring
  have hmP : m^(1/2:ℝ)*m*m^q = m^(q+3/2) := by
    calc
      _ = m^(1/2:ℝ)*m^(1:ℝ)*m^q := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hm,← Real.rpow_add hm]; congr 1; ring
  have hmG : m^(1/2:ℝ)*m^(-(1/2):ℝ) = 1 := by rw [← Real.rpow_add hm]; norm_num
  have hyE : Y^(4*N-2)*(Y^(2*N))^(-q-1) = Y^(-1:ℝ) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    nlinarith only [hcanon]
  have hyG : Y^(4*N-2)*(Y^(2*N))^(-(3/2):ℝ) = Y^(N-2) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    ring
  have he : Real.sqrt m*(2*N*Y^(2*N-1))^2*
      (E*m*m^q*(Y^(2*N))^(-q-1)+m^(-(1/2):ℝ)*(Y^(2*N))^(-(3/2):ℝ)) =
      4*N^2*(E*m^(q+3/2)*Y^(-1:ℝ)+Y^(N-2)) := by
    rw [hJ2,Real.sqrt_eq_rpow]
    calc
      _ = 4*N^2*(E*(m^(1/2:ℝ)*m*m^q)*(Y^(4*N-2)*(Y^(2*N))^(-q-1))+
          (m^(1/2:ℝ)*m^(-(1/2):ℝ))*(Y^(4*N-2)*(Y^(2*N))^(-(3/2):ℝ))) := by ring
      _ = _ := by rw [hmP,hmG,hyE,hyG,one_mul]
  rw [he] at H
  have Hm := mul_le_mul_of_nonneg_right
    (curve_higher_power_control hY hm hm1 hK hq hYmax hcurve) (by positivity : 0 ≤ Y^(-1:ℝ))
  have hy : Y^(N-1)*Y^(-1:ℝ) = Y^(N-2) := by rw [← Real.rpow_add hY]; congr 1; ring
  rw [mul_assoc,hy] at Hm
  apply H.trans
  have H' := mul_le_mul_of_nonneg_left Hm hE
  nlinarith only [mul_le_mul_of_nonneg_left H' (show 0 ≤ 4*N^2 by positivity)]

end CriticalCollapse.RiiOwnerB
