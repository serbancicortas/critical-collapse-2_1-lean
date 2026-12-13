module

public import CriticalCollapse.Proofs.RiiOwnerB.CurveHigherPower

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Matching-curve power comparison for the cancellation at arXiv v1 L.1866:
the common second/third Region I error loses only n-2 outgoing powers. -/
theorem combinedTrace_curve_power {Y m K N q : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K)
    (hq : 0 ≤ q) (hcurve : Y^(2*N) = K*m^(q+2)) :
    m^(q+1)*Y^(-2:ℝ) ≤ (Real.sqrt K)⁻¹*Y^(N-2) := by
  have hs := congrArg Real.sqrt hcurve
  rw [Real.sqrt_mul hK.le] at hs
  simp only [Real.sqrt_eq_rpow] at hs
  rw [← Real.rpow_mul hY.le,← Real.rpow_mul hm.le] at hs
  have he : 2*N*(1/2:ℝ)=N := by ring
  rw [he] at hs
  have hmP : m^(q+1) = m^((q+2)*(1/2:ℝ))*m^(q/2) := by
    rw [← Real.rpow_add hm]; congr 1 <;> ring
  have hM : m^(q+1) ≤ (Real.sqrt K)⁻¹*Y^N := by
    rw [hmP]
    have H := Real.rpow_le_one hm.le hm1 (by linarith : 0 ≤ q/2)
    calc
      _ ≤ m^((q+2)*(1/2:ℝ))*1 := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by rw [hs,mul_one,Real.sqrt_eq_rpow,← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos hK (1/2:ℝ)).ne',one_mul]
  have H := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ Y^(-2:ℝ))
  have heY : Y^N*Y^(-2:ℝ)=Y^(N-2) := by rw [← Real.rpow_add hY]; congr 1 <;> ring
  simpa only [mul_assoc,heY] using H

/-- All three chart factors of the combined logarithmic-lapse/scalar trace
at arXiv v1 L.1866. The raw Region I errors are kept separate until cancellation. -/
theorem combinedTrace_chart_bound {Y m K k N q δ β Ymax E1 E2 E3 P1 P2 P3 L f1 f2 f3 T : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hK : 0 < K) (hk : 0 < k)
    (hq : 0 ≤ q) (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδβ : β ≤ δ+1/2)
    (hcanon : 2*N*q=2*N-1) (hYmax : Y ≤ Ymax)
    (hcurve : Y^(2*N)=K*m^(q+2)) (hcurveβ : Y=k*m^β)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE3 : 0 ≤ E3)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3) (hL : 0 ≤ L)
    (hf1 : |f1| ≤ E1*m^(δ+1/2)*(Y^(2*N))^(-1/2:ℝ)+
      2*P1*(m^(q+1)*(Y^(2*N))^(-q)+m^δ))
    (hf2 : |f2| ≤ (E2+2*P2)*m^(q+1)*(Y^(2*N))^(-q-1)+L)
    (hf3 : |f3| ≤ (E3+2*P3)*m^(q+1)*(Y^(2*N))^(-q-2))
    (hT : T = (2*N)*(2*N-1)*(2*N-2)*Y^(2*N-3)*f1-
      3*(2*N)^2*(2*N-1)*Y^(4*N-3)*f2+(2*N)^3*Y^(6*N-3)*f3) :
    |T| ≤ ((2*N)*(2*N-1)*(2*N-2)*(E1/k+
      2*P1*((Real.sqrt K)⁻¹+Ymax^(N-1)))+
      3*(2*N)^2*(2*N-1)*((E2+2*P2)*(Real.sqrt K)⁻¹+L*Ymax^(3*N-1))+
      (2*N)^3*(E3+2*P3)*(Real.sqrt K)⁻¹)*Y^(N-2) := by
  have hN0 : 0 ≤ N := by linarith
  have hN1 : 0 ≤ 2*N-1 := by linarith
  have hN2 : 0 ≤ 2*N-2 := by linarith
  have hpow (a b : ℝ) : Y^a*(Y^(2*N))^b=Y^(a+2*N*b) := by
    rw [← Real.rpow_mul hY.le,← Real.rpow_add hY]
  have hbase := combinedTrace_curve_power hY hm hm1 hK hq hcurve
  have hfirstL : m^(δ+1/2)*Y^(N-3) ≤ k⁻¹*Y^(N-2) := by
    have HM := Real.rpow_le_rpow_of_exponent_ge hm hm1 hδβ
    have H : m^(δ+1/2) ≤ Y/k := by rw [hcurveβ,mul_div_cancel_left₀ _ hk.ne']; exact HM
    have HH := mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ Y^(N-3))
    have heY : Y*Y^(N-3)=Y^(N-2) := by
      conv_lhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY]; congr 1; ring
    convert HH using 1 <;> (try rw [← heY]) <;> ring
  have hfirstP : m^δ*Y^(2*N-3) ≤ Ymax^(N-1)*Y^(N-2) := by
    have Hm := Real.rpow_le_one hm.le hm1 hδ
    have HY := Real.rpow_le_rpow hY.le hYmax (by linarith : 0 ≤ N-1)
    calc
      _ ≤ 1*Y^(2*N-3) := mul_le_mul_of_nonneg_right Hm (by positivity)
      _ = Y^(N-1)*Y^(N-2) := by rw [← Real.rpow_add hY]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right HY (by positivity)
  have hlast : Y^(4*N-3) ≤ Ymax^(3*N-1)*Y^(N-2) := by
    rw [show 4*N-3=(3*N-1)+(N-2) by ring,Real.rpow_add hY]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY.le hYmax (by linarith)) (by positivity)
  have H1 : Y^(2*N-3)*|f1| ≤
      (E1/k+2*P1*((Real.sqrt K)⁻¹+Ymax^(N-1)))*Y^(N-2) := by
    have H := mul_le_mul_of_nonneg_left hf1 (by positivity : 0 ≤ Y^(2*N-3))
    have he1 : Y^(2*N-3)*(Y^(2*N))^(-1/2:ℝ)=Y^(N-3) := by rw [hpow]; congr 1; ring
    have he2 : Y^(2*N-3)*(Y^(2*N))^(-q)=Y^(-2:ℝ) := by rw [hpow]; congr 1; nlinarith only [hcanon]
    have HE : Y^(2*N-3)*(E1*m^(δ+1/2)*(Y^(2*N))^(-1/2:ℝ)+
        2*P1*(m^(q+1)*(Y^(2*N))^(-q)+m^δ)) =
        E1*(m^(δ+1/2)*Y^(N-3))+2*P1*(m^(q+1)*Y^(-2:ℝ)+m^δ*Y^(2*N-3)) := by
      linear_combination E1*m^(δ+1/2)*he1 + 2*P1*m^(q+1)*he2
    rw [HE] at H
    have HH := add_le_add (mul_le_mul_of_nonneg_left hfirstL hE1)
      (mul_le_mul_of_nonneg_left (add_le_add hbase hfirstP) (by positivity : 0 ≤ 2*P1))
    apply H.trans
    convert HH using 1 <;> ring
  have H2 : Y^(4*N-3)*|f2| ≤
      ((E2+2*P2)*(Real.sqrt K)⁻¹+L*Ymax^(3*N-1))*Y^(N-2) := by
    have H := mul_le_mul_of_nonneg_left hf2 (by positivity : 0 ≤ Y^(4*N-3))
    have he : Y^(4*N-3)*(Y^(2*N))^(-q-1)=Y^(-2:ℝ) := by rw [hpow]; congr 1; nlinarith only [hcanon]
    have HE : Y^(4*N-3)*((E2+2*P2)*m^(q+1)*(Y^(2*N))^(-q-1)+L) =
        (E2+2*P2)*(m^(q+1)*Y^(-2:ℝ))+L*Y^(4*N-3) := by
      linear_combination (E2+2*P2)*m^(q+1)*he
    rw [HE] at H
    apply H.trans
    have HH := add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ E2+2*P2))
      (mul_le_mul_of_nonneg_left hlast hL)
    convert HH using 1 <;> ring
  have H3 : Y^(6*N-3)*|f3| ≤ (E3+2*P3)*(Real.sqrt K)⁻¹*Y^(N-2) := by
    have H := mul_le_mul_of_nonneg_left hf3 (by positivity : 0 ≤ Y^(6*N-3))
    have he : Y^(6*N-3)*(Y^(2*N))^(-q-2)=Y^(-2:ℝ) := by rw [hpow]; congr 1; nlinarith only [hcanon]
    have HE : Y^(6*N-3)*((E3+2*P3)*m^(q+1)*(Y^(2*N))^(-q-2)) =
        (E3+2*P3)*(m^(q+1)*Y^(-2:ℝ)) := by
      linear_combination (E3+2*P3)*m^(q+1)*he
    rw [HE] at H
    exact H.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ E3+2*P3))
  rw [hT]
  have H := (abs_add_le ((2*N)*(2*N-1)*(2*N-2)*Y^(2*N-3)*f1-
    3*(2*N)^2*(2*N-1)*Y^(4*N-3)*f2) ((2*N)^3*Y^(6*N-3)*f3)).trans
    (add_le_add (abs_sub _ _) le_rfl)
  simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*N),abs_of_nonneg hN1,
    abs_of_nonneg hN2,abs_of_nonneg (by positivity : 0 ≤ Y^(2*N-3)),
    abs_of_nonneg (by positivity : 0 ≤ Y^(4*N-3)),abs_of_nonneg (by positivity : 0 ≤ Y^(6*N-3)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),abs_pow] at H
  have HH := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left H1 (by positivity : 0 ≤ (2*N)*(2*N-1)*(2*N-2)))
    (mul_le_mul_of_nonneg_left H2 (by positivity : 0 ≤ 3*(2*N)^2*(2*N-1))))
    (mul_le_mul_of_nonneg_left H3 (by positivity : 0 ≤ (2*N)^3))
  apply H.trans
  convert HH using 1 <;> ring

end CriticalCollapse.B0ChainARecovery.Prio3
