module

public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
a bounded ratio of positive source monomials gives the exact target weight. -/
theorem monomial_ratio_comparison {X Y a b A B K : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (h : Y^b*X^a ≤ K) :
    Y^(B+b)*X^(A+a) ≤ K*(Y^B*X^A) := by
  have H := mul_le_mul_of_nonneg_right h (show 0 ≤ Y^B*X^A by positivity)
  apply le_trans _ H
  rw [Real.rpow_add hY,Real.rpow_add hX]
  ring_nf
  exact le_rfl

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the four actual source monomial ratios needed by the second scalar and
mixed third derivative estimates are uniformly bounded on 0<m≤X≤1. -/
theorem finalScalar_monomial_ratios {X Y m N q K Ymax : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hmX : m ≤ X) (hX1 : X ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hYm : 0 ≤ Ymax) (hYmax : Y ≤ Ymax)
    (hcurve : Y^N*m^(-1:ℝ) ≤ K) :
    Y*X^(q+1) ≤ Ymax ∧
      Y^(2*N)*X^(-1:ℝ) ≤ K^2 ∧
      Y^(N+1)*X^(q+1/2) ≤ K*Ymax ∧
      Y^N*X^(-(1/2):ℝ) ≤ K := by
  have hYN : Y^N ≤ K*m := by
    have H := mul_le_mul_of_nonneg_right hcurve hm.le
    rw [Real.rpow_neg_one] at H
    have he : (Y^N*m⁻¹)*m = Y^N := by field_simp
    rwa [he] at H
  have hYNX := hYN.trans (mul_le_mul_of_nonneg_left hmX hK)
  have hp (a : ℝ) (ha : 0 ≤ a) : X^a ≤ 1 := Real.rpow_le_one hX.le hX1 ha
  refine ⟨(mul_le_mul hYmax (hp (q+1) (by linarith)) (by positivity) hYm).trans_eq (mul_one _),?_,?_,?_⟩
  · have Hsq := (sq_le_sq₀ (by positivity : 0 ≤ Y^N) (by positivity : 0 ≤ K*X)).2 hYNX
    have H := mul_le_mul_of_nonneg_right Hsq (show 0 ≤ X^(-1:ℝ) by positivity)
    have hYsq : (Y^N)^2 = Y^(2*N) := by rw [pow_two,← Real.rpow_add hY]; congr 1; ring
    have he : (K*X)^2*X^(-1:ℝ) = K^2*X := by rw [Real.rpow_neg_one]; field_simp
    rw [hYsq,he] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hX1 (sq_nonneg K)).trans_eq (mul_one _))
  · have H := mul_le_mul (mul_le_mul hYNX hYmax hY.le (by positivity : 0 ≤ K*X))
      (hp (q+1/2) (by linarith)) (by positivity : 0 ≤ X^(q+1/2)) (by positivity : 0 ≤ K*X*Ymax)
    have H' : Y^(N+1)*X^(q+1/2) ≤ K*Ymax*(X*X^(q+1/2)) := by
      have H0 := mul_le_mul_of_nonneg_right (mul_le_mul hYNX hYmax hY.le (by positivity : 0 ≤ K*X))
        (show 0 ≤ X^(q+1/2) by positivity)
      rw [Real.rpow_add hY,Real.rpow_one]
      nlinarith only [H0]
    have he : X*X^(q+1/2) = X^(q+3/2) := by
      conv_lhs => lhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX]; congr 1; ring
    rw [he] at H'
    exact H'.trans ((mul_le_mul_of_nonneg_left (hp (q+3/2) (by linarith))
      (mul_nonneg hK hYm)).trans_eq (mul_one _))
  · have H := mul_le_mul_of_nonneg_right hYNX (show 0 ≤ X^(-(1/2):ℝ) by positivity)
    have he : X*X^(-(1/2):ℝ) = X^(1/2:ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX]; norm_num
    exact H.trans (by rw [mul_assoc,he]; exact (mul_le_mul_of_nonneg_left (hp (1/2) (by norm_num)) hK).trans_eq (mul_one _))

end CriticalCollapse.RiiOwnerB
