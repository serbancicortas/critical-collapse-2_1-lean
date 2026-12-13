module

public import CriticalCollapse.Proofs.Phia285.Scale

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `R1F-T` (REGION-I-FOURTH L.252–261), helper.
Division by the off-centre radius lower bound in `R1F-T`(c)
( L.257–258). -/
lemma r1fT_divideRadius {U V δ r f B k : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hr : δ * U / 4 ≤ r)
    (hf : |2 * r * f| ≤ B * V ^ (-k)) :
    |f| ≤ (2 * B / δ) * (U ^ (-1 : ℝ) * V ^ (-k)) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  calc
    |f| = |2 * r * f| / (2 * r) := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]; field_simp
    _ ≤ (B * V ^ (-k)) / (2 * r) := div_le_div_of_nonneg_right hf (by positivity)
    _ ≤ (B * V ^ (-k)) / (δ * U / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hr])
    _ = _ := by rw [Real.rpow_neg_one]; field_simp

/-- Graph node `R1F-T`, numerical wave-equation estimates for (c), b=1,2
( L.257–258). All derivative identities
are the uncommuted wave equation and its first v-commutation. -/
theorem r1fT_mixedScale (Cr Cf Cg δ : ℝ) (hCr : 0 ≤ Cr) (hCf : 0 ≤ Cf)
    (hCg : 0 ≤ Cg) (hδ : 0 < δ) :
    ∃ C > 0, ∀ U V : ℝ, 0 < U → 0 < V → V ≤ U →
    ∀ r ru rv rvv ruv fu fv fvv fuv fuvv : ℝ,
      δ * U / 4 ≤ r → |ru| ≤ Cr → |rv| ≤ Cr →
      |rvv| ≤ Cr * V ^ (-1 : ℝ) → |ruv| ≤ Cr * V ^ (-1 : ℝ) →
      |fu| ≤ Cf * U ^ (-1 : ℝ) →
      |fv| ≤ Cg * (U ^ (-(1 / 2 : ℝ)) * V ^ (-(1 / 2 : ℝ))) →
      |fvv| ≤ Cg * (U ^ (-(1 / 2 : ℝ)) * V ^ (-(3 / 2 : ℝ))) →
      2 * r * fuv = -(ru * fv) - rv * fu →
      2 * r * fuvv = -3 * rv * fuv - ru * fvv - ruv * fv - rvv * fu →
      |fuv| ≤ C * (U ^ (-1 : ℝ) * V ^ (-1 : ℝ)) ∧
      |fuvv| ≤ C * (U ^ (-1 : ℝ) * V ^ (-2 : ℝ)) := by
  let B₁ := Cr * (Cg + Cf)
  let C₁ := 2 * B₁ / δ
  let B₂ := 3 * Cr * C₁ + Cr * Cg + Cr * Cg + Cr * Cf
  let C₂ := 2 * B₂ / δ
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨1 + C₁ + C₂, by positivity, ?_⟩
  intro U V hU hV hVU r ru rv rvv ruv fu fv fvv fuv fuvv hr hru hrv hrvv hruv hfu hfv hfvv hw hwv
  have hfv' : |fv| ≤ Cg * V ^ (-1 : ℝ) := by
    exact hfv.trans (by
      simpa using (mul_le_mul_of_nonneg_left
        (scale_weight_compare hU hV hVU (a := -(1 / 2)) (b := -(1 / 2)) (A := 0) (B := -1)
        (by norm_num) (by norm_num)) hCg))
  have hfvv' : |fvv| ≤ Cg * V ^ (-2 : ℝ) := by
    exact hfvv.trans (by
      simpa using (mul_le_mul_of_nonneg_left
        (scale_weight_compare hU hV hVU (a := -(1 / 2)) (b := -(3 / 2)) (A := 0) (B := -2)
        (by norm_num) (by norm_num)) hCg))
  have hfu' : |fu| ≤ Cf * V ^ (-1 : ℝ) := by
    exact hfu.trans (by
      simpa using (mul_le_mul_of_nonneg_left
        (scale_weight_compare hU hV hVU (a := -1) (b := 0) (A := 0) (B := -1)
        (by norm_num) (by norm_num)) hCf))
  have hright₁ : |2 * r * fuv| ≤ B₁ * V ^ (-1 : ℝ) := by
    rw [hw]
    calc
      _ ≤ |ru * fv| + |rv * fu| := by simpa only [abs_neg] using abs_sub (-(ru * fv)) (rv * fu)
      _ ≤ Cr * (Cg * V ^ (-1 : ℝ)) + Cr * (Cf * V ^ (-1 : ℝ)) := by rw [abs_mul, abs_mul]; gcongr
      _ = _ := by dsimp [B₁]; ring
  have hfirst := r1fT_divideRadius hU hV hδ hB₁ hr hright₁
  have hfirst' : |fuv| ≤ C₁ * V ^ (-2 : ℝ) := by
    exact hfirst.trans (by
      simpa using (mul_le_mul_of_nonneg_left
        (scale_weight_compare hU hV hVU (a := -1) (b := -1) (A := 0) (B := -2)
        (by norm_num) (by norm_num)) hC₁))
  have hid : V ^ (-1 : ℝ) * V ^ (-1 : ℝ) = V ^ (-2 : ℝ) := by rw [← Real.rpow_add hV]; norm_num
  have hright₂ : |2 * r * fuvv| ≤ B₂ * V ^ (-2 : ℝ) := by
    rw [hwv]
    have ha : |-3 * rv * fuv - ru * fvv - ruv * fv - rvv * fu| ≤
        3 * (|rv| * |fuv|) + |ru| * |fvv| + |ruv| * |fv| + |rvv| * |fu| := by
      have h1 := abs_sub (-3 * rv * fuv - ru * fvv - ruv * fv) (rvv * fu)
      have h2 := abs_sub (-3 * rv * fuv - ru * fvv) (ruv * fv)
      have h3 := abs_sub (-3 * rv * fuv) (ru * fvv)
      norm_num [abs_mul] at h1 h2 h3 ⊢
      nlinarith only [h1, h2, h3]
    calc
      _ ≤ 3 * (|rv| * |fuv|) + |ru| * |fvv| + |ruv| * |fv| + |rvv| * |fu| := ha
      _ ≤ 3 * (Cr * (C₁ * V ^ (-2 : ℝ))) + Cr * (Cg * V ^ (-2 : ℝ)) +
          (Cr * V ^ (-1 : ℝ)) * (Cg * V ^ (-1 : ℝ)) +
          (Cr * V ^ (-1 : ℝ)) * (Cf * V ^ (-1 : ℝ)) := by gcongr
      _ = _ := by dsimp [B₂]; simp only [← hid]; ring
  have hsecond := r1fT_divideRadius hU hV hδ hB₂ hr hright₂
  exact ⟨hfirst.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hC₂]) (by positivity)),
    hsecond.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hC₂]) (by positivity))⟩

end CriticalCollapse.Phia285
