module

public import CriticalCollapse.Proofs.Rii283.BoundaryControl

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (B2). The relative outgoing error and the tangential identity
give the two source weights at the matching curve. -/
theorem rr64A_curveScalarErrorWeights {c U Y f eV eU k A B : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hY : 0 < Y) (hYU : Y ≤ U)
    (hc : |c| ≤ 1) (hx : c^2 ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let α := alphaC c
    |f-c/(Y+Real.sqrt (U*Y))| ≤ A*U^(1-α) →
    |eV| ≤ B*U^(2-α)*|f| →
    eU = -k*eV → 0 ≤ k → k*U = (c^2+2)*Y →
    |eV| ≤ (B*(1+A))*U^(3/2-α)*Y^(-1/2:ℝ) ∧
    |eU| ≤ (3*B*(1+A))*U^(1-α)*Real.sqrt (Y/U) ∧
    |eU| ≤ (3*B*(1+A))*U^(1-α) := by
  intro α hf heV heU hk hspeed
  let Z := Real.sqrt (U*Y)
  have hZ : 0 < Z := Real.sqrt_pos.2 (mul_pos hU hY)
  have hZle : Z ≤ U := by
    calc
      _ ≤ Real.sqrt (U*U) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYU hU.le)
      _ = _ := by rw [← pow_two,Real.sqrt_sq hU.le]
  have hα : α ≤ 2 := by
    change c^2*(c^2+1) ≤ 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ c^2+2 by positivity)]
  have hMain : Z*|c/(Y+Z)| ≤ 1 := by
    rw [abs_div,abs_of_pos (add_pos hY hZ),← mul_div_assoc]
    apply (div_le_one (add_pos hY hZ)).2
    nlinarith only [mul_le_mul_of_nonneg_left hc hZ.le,hY]
  have hErr : Z*|f-c/(Y+Z)| ≤ A := by
    calc
      _ ≤ Z*(A*U^(1-α)) := mul_le_mul_of_nonneg_left hf hZ.le
      _ ≤ U*(A*U^(1-α)) := mul_le_mul_of_nonneg_right hZle (by positivity)
      _ = A*U^(2-α) := by
        rw [show (2-α) = (1-α)+1 by ring,Real.rpow_add_one hU.ne']
        ring
      _ ≤ A := mul_le_of_le_one_right hA
        (Real.rpow_le_one hU.le hU1 (sub_nonneg.mpr hα))
  have hF : |f| ≤ (1+A)/Z := (le_div_iff₀ hZ).2 (by
    have h := mul_le_mul_of_nonneg_left
      (abs_sub_le f (c/(Y+Z)) (0:ℝ)) hZ.le
    simp only [sub_zero,mul_add] at h
    nlinarith only [h,hErr,hMain])
  have hZpower : Z⁻¹ = U^(-1/2:ℝ)*Y^(-1/2:ℝ) := by
    dsimp only [Z]
    rw [Real.sqrt_eq_rpow,Real.mul_rpow hU.le hY.le,mul_inv,
      show (-1/2:ℝ) = -(1/2) by norm_num,Real.rpow_neg hU.le,Real.rpow_neg hY.le]
  have hOut := heV.trans (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ B*U^(2-α)))
  have hOut' : |eV| ≤ (B*(1+A))*U^(3/2-α)*Y^(-1/2:ℝ) := by
    refine hOut.trans_eq ?_
    rw [div_eq_mul_inv,hZpower]
    calc
      _ = (B*(1+A))*(U^(2-α)*U^(-1/2:ℝ))*Y^(-1/2:ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hU,show 2-α+(-1/2:ℝ) = 3/2-α by ring]
  have hk' : k ≤ 3*Y/U := (le_div_iff₀ hU).2 (by rw [hspeed]; gcongr; linarith)
  have hS : Real.sqrt (Y/U) = Y^(1/2:ℝ)*U^(-1/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hY.le hU.le,div_eq_mul_inv,show (-1/2:ℝ) = -(1/2) by norm_num,Real.rpow_neg hU.le]
  have hIn : |eU| ≤ (3*B*(1+A))*U^(1-α)*Real.sqrt (Y/U) := by
    rw [heU,abs_mul,abs_neg,abs_of_nonneg hk]
    refine (mul_le_mul hk' hOut' (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [hS,div_eq_mul_inv,← Real.rpow_neg_one U]
    calc
      _ = (3*B*(1+A))*(U^(-1:ℝ)*U^(3/2-α))*(Y*Y^(-1/2:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hU,show -1+(3/2-α) = 1-α+(-1/2:ℝ) by ring,
          Real.rpow_add hU,show Y*Y^(-1/2:ℝ) = Y^(1/2:ℝ) by
            rw [mul_comm,← Real.rpow_add_one hY.ne']; norm_num]
        ring
  exact ⟨hOut',hIn,hIn.trans (mul_le_of_le_one_right (by positivity)
    ((Real.sqrt_le_one).2 ((div_le_one hU).2 hYU)))⟩

end CriticalCollapse.RrChainB
