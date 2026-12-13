module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- S2-K20 on the Region I side of the matching curve (BDFAM-CLOSE
section 2.6): an inverse power of the raw outgoing coordinate is
controlled by the lower matching-curve width. -/
private theorem regionI_inverse_monomial {U t K a b d : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K)
    (hlo : K * U ^ (a + 2) ≤ t) (hb : b ≤ 0) (hd : d + (a + 2) * b ≥ 0) :
    U ^ d * t ^ b ≤ K ^ b := by
  calc
    _ ≤ U ^ d * (K * U ^ (a + 2)) ^ b := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hb) (by positivity)
    _ = K ^ b * U ^ (d + (a + 2) * b) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hU.le, Real.rpow_add hU]
      ring
    _ ≤ K ^ b := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hU.le hU1 hd)

/-- S2-K20 on the Region I side of the matching curve (BDFAM-CLOSE
section 2.6): the radius jets have raw weights t⁻¹ and t⁻² and the
scalar jets have the Garfinkle weights U⁻½t⁻³⁄² and U⁻½t⁻⁵⁄². This
absorbs the full nonlinear errors using the lower width. -/
theorem secondStrip_regionI_raw_weights {a K C : ℝ}
    (ha : 7 / 8 ≤ a) (ha1 : a ≤ 1) (hK : 0 < K) (hC : 0 ≤ C) :
    ∃ B ≥ 1, ∀ {U t r r₂ r₃ φ₂ φ₃ : ℝ}, 0 < U → U ≤ 1 → 0 < t →
      K * U ^ (a + 2) ≤ t → r ≤ U →
      |r₂| ≤ C * (r * (U / t) ^ (a + 1)) →
      |r₃| ≤ C * (U ^ (a + 2) * t ^ (-a - 2)) →
      |φ₂| ≤ C * (U ^ (-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) +
        r * U ^ a * t ^ (-a - 1)) →
      |φ₃| ≤ C * (U ^ (-1 / 2 : ℝ) * t ^ (-5 / 2 : ℝ) +
        U ^ (a + 1) * t ^ (-a - 2)) →
      |r₂| ≤ B * t ^ (-1 : ℝ) ∧ |r₃| ≤ B * t ^ (-2 : ℝ) ∧
      |φ₂| ≤ B * (U ^ (-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) ∧
      |φ₃| ≤ B * (U ^ (-1 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) := by
  have hA : 0 ≤ a := by linarith
  have haA : 0 ≤ a * (1 - a) := mul_nonneg hA (by linarith)
  let B := 1 + C * K ^ (-a) + C * (1 + K ^ (1/2-a))
  have hBCr : C * K ^ (-a) ≤ B := by
    dsimp [B]
    have h := mul_nonneg hC (by positivity : 0 ≤ 1 + K ^ (1/2-a))
    linarith
  have hBCp : C * (1 + K ^ (1/2-a)) ≤ B := by
    dsimp [B]
    have h := mul_nonneg hC (by positivity : 0 ≤ K ^ (-a))
    linarith
  refine ⟨B,by
    dsimp [B]
    have h₁ : 0 ≤ C * K ^ (-a) := by positivity
    have h₂ : 0 ≤ C * (1 + K ^ (1/2-a)) := by positivity
    linarith,?_⟩
  intro U t r r₂ r₃ φ₂ φ₃ hU hU1 ht hlo hr hr₂ hr₃ hφ₂ hφ₃
  have hR := regionI_inverse_monomial hU hU1 hK hlo
    (by linarith : -a ≤ 0) (by nlinarith only [ha1,haA] : a+2+(a+2)*(-a) ≥ 0)
  have hP := regionI_inverse_monomial hU hU1 hK hlo
    (by linarith : 1/2-a ≤ 0)
    (by nlinarith only [ha1,haA] : a+3/2+(a+2)*(1/2-a) ≥ 0)
  have hr₂' : r * (U / t) ^ (a + 1) ≤ K ^ (-a) * t ^ (-1 : ℝ) := calc
    _ ≤ U * (U / t) ^ (a+1) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (U ^ (a+2) * t ^ (-a)) * t ^ (-1:ℝ) := by
      rw [Real.div_rpow hU.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le,
        mul_assoc, ← Real.rpow_add ht]
      have he : U * U ^ (a + 1) = U ^ (a + 2) := by
        calc
          _ = U ^ (1 : ℝ) * U ^ (a + 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hU]; congr 1 <;> ring
      rw [← mul_assoc, he]
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)
  have hr₃' : U ^ (a+2) * t ^ (-a-2) ≤ K ^ (-a) * t ^ (-2:ℝ) := calc
    _ = (U ^ (a+2) * t ^ (-a)) * t ^ (-2:ℝ) := by
      rw [mul_assoc,← Real.rpow_add ht]
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)
  have hφ₂' : r * U ^ a * t ^ (-a-1) ≤
      K ^ (1/2-a) * (U ^ (-1/2:ℝ) * t ^ (-3/2:ℝ)) := calc
    _ ≤ U * U ^ a * t ^ (-a-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)
    _ = (U ^ (a+3/2) * t ^ (1/2-a)) * (U ^ (-1/2:ℝ) * t ^ (-3/2:ℝ)) := by
      rw [show U * U ^ a = U ^ (1+a) by nth_rw 1 [← Real.rpow_one U]; rw [← Real.rpow_add hU]]
      calc
        _ = (U ^ (a+3/2) * U ^ (-1/2:ℝ)) * (t ^ (1/2-a) * t ^ (-3/2:ℝ)) := by
          rw [← Real.rpow_add hU,← Real.rpow_add ht]
          congr 2 <;> ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)
  have hφ₃' : U ^ (a+1) * t ^ (-a-2) ≤
      K ^ (1/2-a) * (U ^ (-1/2:ℝ) * t ^ (-5/2:ℝ)) := calc
    _ = (U ^ (a+3/2) * t ^ (1/2-a)) * (U ^ (-1/2:ℝ) * t ^ (-5/2:ℝ)) := by
      calc
        _ = (U ^ (a+3/2) * U ^ (-1/2:ℝ)) * (t ^ (1/2-a) * t ^ (-5/2:ℝ)) := by
          rw [← Real.rpow_add hU,← Real.rpow_add ht]
          congr 2 <;> ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · exact hr₂.trans ((mul_le_mul_of_nonneg_left hr₂' hC).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBCr (by positivity)))
  · exact hr₃.trans ((mul_le_mul_of_nonneg_left hr₃' hC).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBCr (by positivity)))
  · apply hφ₂.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hφ₂' _) hC).trans ?_)
    rw [← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBCp (by positivity)
  · apply hφ₃.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hφ₃' _) hC).trans ?_)
    rw [← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBCp (by positivity)

end CriticalCollapse.MiscBGB
