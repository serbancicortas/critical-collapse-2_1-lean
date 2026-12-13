module

public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3

/-- Curve-weight contribution to P:main-proposition-region-ii#dV3-phi
(source L.1785--1787). On the exact matching curve all three correction
weights are bounded by the source trace power, at a point-independent constant. -/
theorem scalarThird_curve_correction_weights {Y m K N q Ymax : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K)
    (hN : 4 ≤ N) (hq : 0 ≤ q) (hYmax : Y ≤ Ymax)
    (hcurve : Y^(2*N) = K*m^(q+2)) :
    m^(3*q+7/2)+Y^(2*N-3)*m^(-1:ℝ)+
      m^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) ≤
      (K^(-(N-3)/(2*N))+Real.sqrt K+Ymax)*Y^(N-3) := by
  let e := (N-3)/(2*N)
  have hN0 : 0 < N := by linarith only [hN]
  have he0 : 0 ≤ e := div_nonneg (by linarith only [hN]) (by positivity)
  have he1 : e ≤ 1/2 := by
    dsimp [e]
    rw [div_le_iff₀ (by positivity : 0 < 2*N)]
    linarith
  have heq : (2*N)*e = N-3 := by dsimp [e]; field_simp
  have hYe : Y^(N-3) = K^e*m^((q+2)*e) := by
    have H := congrArg (fun t : ℝ => t^e) hcurve
    rw [← Real.rpow_mul hY.le,Real.mul_rpow hK.le (Real.rpow_nonneg hm.le _),
      ← Real.rpow_mul hm.le,heq] at H
    exact H
  have hexp : (q+2)*e ≤ 3*q+7/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ q+2),hq]
  have hfirst : m^(3*q+7/2) ≤ K^(-e)*Y^(N-3) := by
    rw [hYe]
    have hp : K^(-e)*K^e = 1 := by rw [← Real.rpow_add hK]; simp
    rw [← mul_assoc,hp,one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hm hm1 hexp
  have hsecond : Y^(2*N-3)*m^(-1:ℝ) ≤ Real.sqrt K*Y^(N-3) := by
    have H := (RiiOwnerB.curve_sqrt_power_control hY hm hm1 hK hq hcurve).1
    have he : Y^(2*N-3)*m^(-1:ℝ) = Y^(N-3)*(Y^N*m^(-1:ℝ)) := by
      rw [← mul_assoc,← Real.rpow_add hY]; congr 2; ring
    rw [he]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hY.le (N-3))
  have hthird : m^(q+3/2)*Y^(N-2)*m^(-1/2:ℝ) ≤ Ymax*Y^(N-3) := by
    have hp : m^(q+3/2)*m^(-1/2:ℝ) = m^(q+1) := by
      rw [← Real.rpow_add hm]; congr 1; ring
    have hy : Y^(N-2) = Y*Y^(N-3) := by
      conv_rhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY]; congr 1; ring
    have hsmall := Real.rpow_le_one hm.le hm1 (by linarith : 0 ≤ q+1)
    calc
      _ = m^(q+1)*Y^(N-2) := by rw [mul_right_comm,hp]
      _ ≤ Y^(N-2) := by nlinarith only [mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hY.le (N-2))]
      _ ≤ Ymax*Y^(N-3) := by rw [hy]; exact mul_le_mul_of_nonneg_right hYmax (by positivity)
  have hcoef : K^(-e) = K^(-(N-3)/(2*N)) := by congr 1; dsimp [e]; ring
  rw [hcoef] at hfirst
  nlinarith only [hfirst,hsecond,hthird]

end CriticalCollapse.B0ChainARecovery.Prio3
