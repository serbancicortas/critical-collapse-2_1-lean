module

public import CriticalCollapse.Proofs.Rii283.Algebra

@[expose] public section

namespace CriticalCollapse.Rii283

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1606): the two positive terms in the leading reciprocal lapse give
uniform upper and lower comparison constants. -/
lemma reciprocal_model_comparison {S Z a b e : ℝ} (hS : 0 < S) (hZ : 0 ≤ Z)
    (ha : 0 < a) (hb : 0 < b) (he : |e| ≤ 1 / 2) :
    (1 / (2 * max a b)) * (S + Z)⁻¹ ≤ (a * S + b * Z)⁻¹ * (1 + e) ∧
      (a * S + b * Z)⁻¹ * (1 + e) ≤ (3 / (2 * min a b)) * (S + Z)⁻¹ := by
  have hD : 0 < a * S + b * Z := by positivity
  have hW : 0 < S + Z := by positivity
  have hm : 0 < min a b := lt_min ha hb
  have hM : 0 < max a b := lt_max_of_lt_left ha
  have hDlo : min a b * (S + Z) ≤ a * S + b * Z := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a b) hS.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_right a b) hZ
    nlinarith
  have hDhi : a * S + b * Z ≤ max a b * (S + Z) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left a b) hS.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right a b) hZ
    nlinarith
  have hlow := inv_anti₀ hD hDhi
  have hupp := inv_anti₀ (mul_pos hm hW) hDlo
  have he0 : 1 / 2 ≤ 1 + e := by linarith [(abs_le.mp he).1]
  have he1 : 1 + e ≤ 3 / 2 := by linarith [(abs_le.mp he).2]
  constructor
  · calc
      _ = (max a b * (S + Z))⁻¹ * (1 / 2) := by rw [mul_inv_rev]; ring
      _ ≤ (a * S + b * Z)⁻¹ * (1 + e) :=
        mul_le_mul hlow he0 (by norm_num) (inv_nonneg.mpr hD.le)
  · calc
      _ ≤ (min a b * (S + Z))⁻¹ * (3 / 2) :=
        mul_le_mul hupp he1 (by linarith) (by positivity)
      _ = _ := by rw [mul_inv_rev]; ring

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1606): the explicit outgoing radius model is comparable to `1+z`. -/
lemma outgoing_radius_model_comparison {z k : ℝ} (hz : 0 ≤ z) (_hk : 0 < k) :
    min (1 / 2) k * (1 + z) ≤ 1 / 2 + k * z ∧
      1 / 2 + k * z ≤ max (1 / 2) k * (1 + z) := by
  have h1 := min_le_left (1 / 2 : ℝ) k
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) k) hz
  have h3 := le_max_left (1 / 2 : ℝ) k
  have h4 := mul_le_mul_of_nonneg_right (le_max_right (1 / 2 : ℝ) k) hz
  constructor <;> nlinarith

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1606): exact cancellation of the two comparison weights in `Ω²=γ ∂v r`. -/
lemma preliminary_weight_product {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (Y ^ q * X ^ (-q) + X ^ (2 : ℝ))⁻¹ *
      (1 + X ^ (q + 2) * Y ^ (-q)) = X ^ q * Y ^ (-q) := by
  have hXp : X ^ q ≠ 0 := (Real.rpow_pos_of_pos hX q).ne'
  have hYp : Y ^ q ≠ 0 := (Real.rpow_pos_of_pos hY q).ne'
  have hden : Y ^ q * X ^ (-q) + X ^ (2 : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_add hX, Real.rpow_neg hX.le, Real.rpow_neg hY.le]
  field_simp

end CriticalCollapse.Rii283
