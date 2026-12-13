module

public import CriticalCollapse.Proofs.P51x289.Rows

@[expose] public section
namespace CriticalCollapse.ExtOwnerC

/-- Graph node P51E3-BASE, two-sided perturbation intermediate
: the source error threshold doubles a
comparison constant, preserving the lower as well as the upper bound. -/
theorem base_twoSided_perturbation {C T E a b : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T)
    (hdata : C⁻¹*T ≤ |b| ∧ |b| ≤ C*T) (herr : |a-b| ≤ E)
    (hsmall : (2*C)*E ≤ T) :
    (2*C)⁻¹*T ≤ |a| ∧ |a| ≤ (2*C)*T := by
  have hCp : 0 < C := by linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans herr
  have hlow : T ≤ C*|b| := by
    have h := mul_le_mul_of_nonneg_left hdata.1 hCp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] using h
  have hdiff : |b|-|a| ≤ E := (abs_sub_abs_le_abs_sub b a).trans (by simpa [abs_sub_comm] using herr)
  have hdiff' : |a| ≤ E+|b| := by
    have h := abs_add_le (a-b) b
    rw [sub_add_cancel] at h
    linarith
  have hCT : T ≤ C*T := by nlinarith
  have hET : E ≤ T := by nlinarith
  constructor
  · rw [inv_mul_eq_div]
    apply (div_le_iff₀ (show 0 < 2*C by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hdiff hCp.le]
  · nlinarith

/-- Graph node P51E3-BASE, H1 intermediate:
B-s and x<=1/2 preserve both logarithmic scalar bounds with constant 2C_H. -/
theorem p51e3Base_h1 {x w C_H C_P V₀ φ φ₀ : ℝ}
    (hx : 0 < x) (hxhalf : x ≤ 1/2) (hw : 0 ≤ w)
    (hCH : 1 ≤ C_H) (hCP : 0 ≤ C_P) (hV : 0 ≤ V₀)
    (hsmall : C_P*V₀ ≤ Real.log 2/(2*C_H))
    (hdata : C_H⁻¹*|Real.log x| ≤ |φ₀| ∧ |φ₀| ≤ C_H*|Real.log x|)
    (herr : |φ-φ₀| ≤ C_P*V₀*x^w) :
    (2*C_H)⁻¹*|Real.log x| ≤ |φ| ∧ |φ| ≤ (2*C_H)*|Real.log x| := by
  have hCHp : 0 < C_H := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hpow : x^w ≤ 1 := Real.rpow_le_one hx.le hx1 hw
  have hlog : Real.log 2 ≤ |Real.log x| := by
    have hh := Real.log_le_log hx hxhalf
    have hxlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv] at hh
    rw [abs_of_nonpos hxlog]
    linarith
  apply base_twoSided_perturbation hCH (abs_nonneg _) hdata herr
  have h1 : (2*C_H)*(C_P*V₀) ≤ Real.log 2 := by
    have h := (le_div_iff₀ (show 0 < 2*C_H by positivity)).mp hsmall
    nlinarith
  have h2 : (2*C_H)*(C_P*V₀*x^w) ≤ (2*C_H)*(C_P*V₀) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCP hV)) (show 0 ≤ 2*C_H by positivity)
  exact h2.trans (h1.trans hlog)

/-- Graph node P51E3-BASE, H2 intermediate:
the same B-s threshold preserves both inverse-u scalar derivative bounds. -/
theorem p51e3Base_h2 {x w C_H C_P V₀ dφ dφ₀ : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hw : 0 ≤ w)
    (hCH : 1 ≤ C_H)
    (hsmall : C_P*V₀ ≤ Real.log 2/(2*C_H))
    (hdata : C_H⁻¹*x⁻¹ ≤ |dφ₀| ∧ |dφ₀| ≤ C_H*x⁻¹)
    (herr : |dφ-dφ₀| ≤ C_P*V₀*x^(w-1)) :
    (2*C_H)⁻¹*x⁻¹ ≤ |dφ| ∧ |dφ| ≤ (2*C_H)*x⁻¹ := by
  have hCHp : 0 < C_H := by linarith
  have hpow : x^w ≤ 1 := Real.rpow_le_one hx.le hx1 hw
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  have h1 : (2*C_H)*(C_P*V₀) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2*C_H by positivity)).mp hsmall
    nlinarith
  apply base_twoSided_perturbation hCH (by positivity) hdata herr
  have he : x^(w-1) = x^w*x⁻¹ := by
    rw [show w-1 = w+(-1:ℝ) by ring,Real.rpow_add hx,Real.rpow_neg_one]
  rw [he]
  calc
    (2*C_H)*(C_P*V₀*(x^w*x⁻¹)) = ((2*C_H)*(C_P*V₀)*x^w)*x⁻¹ := by ring
    _ ≤ 1*x⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [one_mul] using mul_le_mul h1 hpow (by positivity : 0 ≤ x^w) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := one_mul _

/-- Graph node P51E3-BASE, H3 intermediate:
the low scalar jets retain the sharper C_H+C_P V_0 coefficient before
it is bounded by 2C_H using B-s. -/
theorem p51e3Base_h3 (j : ℕ) {x w C_H C_P V₀ a b : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hw : 0 ≤ w)
    (hCH : 1 ≤ C_H) (hCP : 0 ≤ C_P) (hV : 0 ≤ V₀)
    (hsmall : C_P*V₀ ≤ Real.log 2/(2*C_H))
    (hdata : |b| ≤ C_H*x^((j:ℝ)*w))
    (herr : |a-b| ≤ C_P*V₀*x^(((j:ℝ)+1)*w)) :
    |a| ≤ (C_H+C_P*V₀)*x^((j:ℝ)*w) ∧ |a| ≤ (2*C_H)*x^((j:ℝ)*w) := by
  have hCHp : 0 < C_H := by linarith
  have hpow : x^w ≤ 1 := Real.rpow_le_one hx.le hx1 hw
  have he : |a-b| ≤ (C_P*V₀)*x^((j:ℝ)*w) := by
    apply herr.trans
    rw [show ((j:ℝ)+1)*w = (j:ℝ)*w+w by ring,Real.rpow_add hx]
    have hh := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (C_P*V₀)*x^((j:ℝ)*w) by positivity)
    simpa only [mul_one,mul_assoc] using hh
  have hs : |a| ≤ (C_H+C_P*V₀)*x^((j:ℝ)*w) := by
    have hh := abs_add_le (a-b) b
    rw [sub_add_cancel] at hh
    nlinarith
  have hc : C_P*V₀ ≤ C_H := by
    have hh := (le_div_iff₀ (show 0 < 2*C_H by positivity)).mp hsmall
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith [mul_nonneg hCP hV]
  exact ⟨hs,hs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end CriticalCollapse.ExtOwnerC
