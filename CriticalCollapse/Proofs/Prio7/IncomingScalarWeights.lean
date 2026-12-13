module

public import CriticalCollapse.Proofs.Prio7.NormalizedBackground

@[expose] public section
namespace CriticalCollapse.Prio7

/-- Graph node RR-63-DC2 (RR-63D-C2 §5.1).
The D1v source weights imply that the perturbed outgoing scalar jet
retains the background's inverse-square-root weight. -/
theorem rr63Dc2_perturbedScalarVMajorant
    {U V s theta δ eps B C W bv av : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hU1 : U ≤ 1)
    (hθ : theta ≤ 1/2) (hδ : 0 ≤ δ)
    (heps : eps ∈ Set.Icc (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hSmall : U^2*(U/V)^s ≤ W)
    (hBg : |bv| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))
    (hDif : |av-(1-eps)*bv| ≤ C*eps*(U*(U/V)^(s+theta)+U^δ)) :
    |av| ≤ (B+C*(W+1))*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := by
  let X := U/V
  let w := U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)
  have hw : 0 < w := by dsimp [w]; positivity
  have hX : 1 ≤ X := (one_le_div hV).2 hVU
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hV1 : V ≤ 1 := hVU.trans hU1
  have h1 : 1 ≤ w := by
    have h₁ : 1 ≤ U^(-(1:ℝ)/2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (by norm_num)
    have h₂ : 1 ≤ V^(-(1:ℝ)/2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hV hV1 (by norm_num)
    simpa only [one_mul] using mul_le_mul h₁ h₂ zero_le_one (zero_le_one.trans h₁)
  have hWgt : U*X^(s+theta) ≤ W*w := by
    have hEq : U*X^(s+theta) = U^2*X^(s+theta-1/2)*w := by
      dsimp only [w]
      have hx : X^((1:ℝ)/2) = U^((1:ℝ)/2)/V^((1:ℝ)/2) :=
        Real.div_rpow hU.le hV.le _
      have h₂ : V^(-(1:ℝ)/2) = (V^((1:ℝ)/2))⁻¹ := by
        simpa only [neg_div] using Real.rpow_neg hV.le ((1:ℝ)/2)
      calc
        _ = U*X^(s+theta-1/2)*X^((1:ℝ)/2) := by
          rw [mul_assoc,← Real.rpow_add hX0,sub_add_cancel]
        _ = U^2*X^(s+theta-1/2)*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) := by
          have hmul : U*U^((1:ℝ)/2) = U^2*U^(-(1:ℝ)/2) := by
            calc
              _ = U^(1+1/2 : ℝ) := by
                nth_rw 1 [← Real.rpow_one U]
                exact (Real.rpow_add hU _ _).symm
              _ = U^(2+(-(1:ℝ)/2)) := by congr 1; norm_num
              _ = _ := by rw [Real.rpow_add hU,Real.rpow_two]
          rw [hx,div_eq_mul_inv (U^((1:ℝ)/2)) (V^((1:ℝ)/2)),← h₂]
          linear_combination X^(s+theta-1/2)*V^(-(1:ℝ)/2)*hmul
    rw [hEq]
    refine mul_le_mul_of_nonneg_right (?_ : U^2*X^(s+theta-1/2) ≤ W) hw.le
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hθ])) (sq_nonneg _)).trans hSmall
  have hDif' : |av-(1-eps)*bv| ≤ C*(W+1)*w := by
    refine hDif.trans ?_
    have hUδ := (Real.rpow_le_one hU.le hU1 hδ).trans h1
    calc
      _ ≤ (C*1)*(W*w+w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heps.2 hC) (add_le_add hWgt hUδ) (by positivity) (by positivity)
      _ = _ := by ring
  have hScale : |(1-eps)*bv| ≤ B*w := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [heps.1] : 1-eps ≤ 1)
      (abs_nonneg bv)).trans (by simpa only [one_mul,mul_assoc,w] using hBg)
  have hTriangle := abs_sub_le av ((1-eps)*bv) (0:ℝ)
  simp only [sub_zero] at hTriangle
  exact hTriangle.trans ((add_le_add hDif' hScale).trans_eq (by dsimp [w]; ring))

end CriticalCollapse.Prio7
